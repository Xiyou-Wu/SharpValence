import Lean_Code.Proofs.Volume.Vertices

/-! No endpoint angle in a nondegenerate geodesic triangle is zero or π. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory Arc

private theorem incline_gap {a : ℝ} {g h : Arc}
    (hg : 0 < g.height a) (he : g.height a = h.height a)
    (hne : g.center ≠ h.center) : |g.incl a - h.incl a| ∈ Ioo (0:ℝ) π := by
  have hh : 0 < h.height a := he ▸ hg
  have hb := g.incl_range hg
  have hc := h.incl_range hh
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr ?_),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  rcases hne.lt_or_gt with h|h
  · exact (incl_lt hg he h).ne
  · exact (incl_lt hh he.symm h).ne'

private theorem proper_gap {a b c : ℝ} {g h k : Arc} (hab : a < b) (hbc : b < c)
    (ha : 0 < g.height a) (hb : 0 < g.height b) (hc : 0 < h.height c)
    (ea : g.height a = k.height a) (eb : g.height b = h.height b)
    (ec : h.height c = k.height c) (hne : g.height b ≠ k.height b) :
    ∀ i, angles a b c g h k i ∈ Ioo (0:ℝ) π := by
  have hkA : 0 < k.height a := ea ▸ ha
  have hkC : 0 < k.height c := ec ▸ hc
  have hkB := covers_of_endpoints hkA hkC b ⟨hab.le,hbc.le⟩
  have hhB : 0 < h.height b := eb ▸ hb
  have hd : k.center ≠ g.center ∧ h.center ≠ g.center ∧ h.center ≠ k.center := by
    rcases hne.lt_or_gt with hu|hu
    · have hl := center_right hab ha ea hb hu
      have hr := center_left hbc hc ec hhB (eb ▸ hu)
      exact ⟨hl.ne',(hl.trans hr).ne',hr.ne'⟩
    · have hl := center_right hab hkA ea.symm hkB hu
      have hr := center_left hbc hkC ec.symm hkB (eb ▸ hu)
      exact ⟨hl.ne,(hr.trans hl).ne,hr.ne⟩
  intro i
  fin_cases i
  · exact incline_gap hkA ea.symm hd.1
  · have H := incline_gap hhB eb.symm hd.2.1
    exact ⟨sub_pos.mpr H.2,sub_lt_self _ H.1⟩
  · exact incline_gap hc ec hd.2.2

theorem Triangle.interior_angle (t : Triangle) (i : Fin 3) : t.angle i ∈ Ioo (0:ℝ) π := by
  cases t with
  | left A B C e h r =>
    have hac := e.trans_lt r
    have hg : 0 < (A.link C).height A.x := by simpa using A.pos
    have hh : 0 < (A.link C).height C.x := by rw [A.right _ hac]; exact C.pos
    have he : (A.link C).height C.x = (B.link C).height C.x := by rw [A.right _ hac,B.right _ r]
    have hlt : (A.link C).height A.x < (B.link C).height A.x := by rw [A.left,e,B.left]; exact h
    fin_cases i
    · change π/2 - (A.link C).incl A.x ∈ _
      constructor <;> linarith [(A.link C).incl_range hg]
    · change π/2 + (B.link C).incl A.x ∈ _
      constructor <;> linarith [(B.link C).incl_range (hg.trans hlt)]
    · exact incline_gap hh he (center_left hac hh he hg hlt).ne'
  | right A B C e h r =>
    have hac := r.trans_eq e
    have hg : 0 < (A.link B).height A.x := by simpa using A.pos
    have hh : 0 < (A.link B).height B.x := by rw [A.right _ r]; exact B.pos
    have he : (A.link B).height A.x = (A.link C).height A.x := by simp
    have hlt : (A.link B).height B.x < (A.link C).height B.x := by rw [A.right _ r,e,A.right _ hac]; exact h
    fin_cases i
    · exact incline_gap (he ▸ hg) he.symm (center_right r hg he hh hlt).ne'
    · change π/2 + (A.link B).incl B.x ∈ _
      constructor <;> linarith [(A.link B).incl_range hh]
    · change π/2 - (A.link C).incl B.x ∈ _
      constructor <;> linarith [(A.link C).incl_range (hh.trans hlt)]
  | proper A B C ab bc nc =>
    exact proper_gap (g:=A.link B) (h:=B.link C) (k:=A.link C) ab bc
      (by simpa using A.pos) (by rw [A.right _ ab]; exact B.pos)
      (by rw [B.right _ bc]; exact C.pos) (by simp) (by rw [A.right _ ab,B.left])
      (by rw [A.right _ (ab.trans bc),B.right _ bc]) (by rw [A.right _ ab]; exact nc) i

end CFMPA.HalfPlane
