import Lean_Code.Proofs.Quant.Paths

/-! A projected edge leg consists of a curve in the source disk, a curve in
the positive sector of the two source vectors and a curve in the target disk.
Only membership in the respective open half-planes is required for the two
end curves. They may backtrack arbitrarily. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Winding Real
open scoped unitInterval
variable {x y z w : ℂ}

theorem Triangle.sector (h : Triangle x y y) (hs : Sector x y z) : Triangle x y z := by
  obtain ⟨a,b,ha,hb,hc,e⟩ := hs
  intro r s q hr ht hq hp
  have he : 0 < r + q*a + (s + q*b) + 0 := by
    rcases hq.eq_or_lt with h0 | h0
    · subst q; linarith
    · linarith [mul_pos h0 hc]
  have hn := h _ _ 0 (by positivity : 0 ≤ r+q*a) (by positivity : 0 ≤ s+q*b) le_rfl he
  rw [e]
  convert hn using 1
  push_cast
  ring

theorem Triangle.slit_of_sector (h : Triangle x y y) (hs : Sector x y z) :
    z/x ∈ Complex.slitPlane := by
  apply slit h.left
  intro r hr
  simpa using h.sector hs r 0 1 hr le_rfl (by norm_num) (by linarith)

theorem Triangle.arg_short (h : Triangle x y z) : |(y/x).arg| < π := by
  have hs : y/x ∈ Complex.slitPlane := by
    apply slit h.left
    intro r hr
    simpa using h r 1 0 hr (by norm_num) le_rfl (by linarith)
  exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.slitPlane_arg_ne_pi hs)⟩

def Leg {x y : ℂ} (γ : Path x y) : Prop :=
  ∃ (u v : ℂ) (l : Path x u) (m : Path u v) (r : Path v y),
    γ = (l.trans m).trans r ∧ (∀ t, 0 < (l t/x).re) ∧ (∀ t, Sector x y (m t)) ∧
    ∀ t, 0 < (r t/y).re

theorem leg_exists (hx : x ≠ 0) (hy : y ≠ 0) : ∃ γ : Path x y, Leg γ := by
  refine ⟨_,x,y,Path.refl x,chord x y,Path.refl y,rfl,?_,chord_sector _ _,?_⟩
  · simp [div_self hx]
  · simp [div_self hy]

theorem Leg.realized {γ : Path x y} (h : Leg γ) (ht : Triangle x y y) :
    (∀ t, γ t ≠ 0) ∧ variation γ = (y/x).arg := by
  obtain ⟨u,v,l,m,r,rfl,hl,hm,hr⟩ := h
  have sl (t) := Complex.mem_slitPlane_iff.mpr (Or.inl (hl t))
  have sr (t) := Complex.mem_slitPlane_iff.mpr (Or.inl (hr t))
  have sm (t) := ht.slit_of_sector (hm t)
  have hl' (t) : l t ≠ 0 := fun h => Complex.slitPlane_ne_zero (sl t) (by simp [h])
  have hr' (t) : r t ≠ 0 := fun h => Complex.slitPlane_ne_zero (sr t) (by simp [h])
  have hm' (t) : m t ≠ 0 := fun h => Complex.slitPlane_ne_zero (sm t) (by simp [h])
  have hv : Sector x y v := by simpa using hm 1
  refine ⟨trans_ne _ _ (trans_ne _ _ hl' hm') hr',?_⟩
  rw [variation_trans _ _ (trans_ne _ _ hl' hm') hr',variation_trans _ _ hl' hm',
    variation_slit ht.left l.continuous sl,variation_slit ht.left m.continuous sm,
    variation_slit ht.middle r.continuous sr]
  simp [div_self ht.left,div_self ht.middle]
  linarith [(ht.sector hv).cocycle]

theorem Triangle.scaled (h : Triangle x y z) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : Triangle ((a:ℂ)*x) ((b:ℂ)*y) ((c:ℂ)*z) := by
  intro r s q hr hs hq hp
  have he : 0 < r*a + s*b + q*c := by
    rcases hr.eq_or_lt with h0 | h0
    · subst r
      rcases hs.eq_or_lt with h0 | h0
      · subst s; have : 0 < q := by linarith
        positivity
      · positivity
    · positivity
  simpa [mul_assoc] using h (r*a) (s*b) (q*c) (by positivity) (by positivity) (by positivity) he

end CFMPA.Quant.Axis
