import Lean_Code.Proofs.Quant.Kind

/-! R2 Lemma 5.3. Read the parents of a common or consecutive center
position. Consecutive child positions can involve at most one foreign
parent: there is always a private vertex between successive apices. -/
noncomputable section
namespace CFMPA.Quant.Physical
open scoped Classical
namespace Program
variable {Y : Type} {q : Program Y}

def crossing (q : Program Y) (x y : q.Ticket) (u : Bool) :=
  x.role = false ∧ y.role = false ∧ q.near x.parent y.parent u ∧
  x.slot = tip (q.last x.parent) u ∧ StepTo y.slot (tip (q.last y.parent) (!u)) (!u)

variable {x y : q.Ticket} {u : Bool}

theorem point_inward {i j m : ℕ} (hj : j ≤ m) {b c : Bool}
    (hi : i = tip m b) (h : StepTo i j c) : b = !c := by
  cases b <;> cases c <;> simp [tip,StepTo] at hi h ⊢ <;> omega

theorem origin (h : q.Stable) (e : q.neighbors x y u) :
    (q.same x.parent y.parent ∧ x.role = y.role ∧ StepTo x.slot y.slot u) ∨
    q.crossing x y u ∨ q.crossing y x (!u) := by
  obtain ⟨i,j,hx,hy,⟨hs,ht⟩,hr,he⟩ := e
  have hl := (h.agree hs).1
  have h₁ := i.le
  have h₂ := j.le
  rcases hx with ⟨hi,hb,ha⟩|⟨hx,hb,v,w,ha,hc,rfl,_,_,hn⟩
  · rcases hy with ⟨hj,hc,hf⟩|⟨hy,hc,w,z,hd,hf,rfl,_,_,hn⟩
    · exact Or.inl ⟨h.trans hi (h.trans hs (h.symm hj)),hb.trans (hr.trans hc.symm),by rw [ha,hf]; exact he⟩
    have hu := point_inward (hl ▸ i.le) hf he.flip
    have hw : w = !u := by simpa using congrArg Bool.not hu
    subst w
    have hz := h.move' hn (h.trans ht (h.symm hi))
    have hg := (h.agree hi).1
    refine Or.inr (Or.inr ⟨hy,hb.trans (hr.trans hc),hz,hd,?_⟩)
    rw [ha,hg,hl,← hf]
    simpa using he
  have hu := point_inward (hl.symm ▸ j.le) hc he
  have hv : v = u := by simpa using congrArg Bool.not hu
  subst v
  rcases hy with ⟨hj,hy,hf⟩|⟨_,_,a,b,hd,hf,rfl,_,_,h'⟩
  · have hz := h.move' hn (h.trans hs (h.symm hj))
    have hg := (h.agree hj).1
    refine Or.inr (Or.inl ⟨hx,hy.trans (hr.symm.trans hb),hz,ha,?_⟩)
    rw [hf,hg,← hl,← hc]
    exact he.flip
  have hp := h.lower i.parent
  cases a <;> cases u <;> simp [StepTo,tip] at hc he hf <;> omega

end Program

variable {n : ℕ} {x y : (p n).Ticket} {u : Bool}

theorem apex_style (hr : x.role = false) (hn : (p n).near x.parent y.parent u)
    (hi : x.slot = tip ((p n).last x.parent) u) : style (n+1) x = Style.middle true := by
  rw [spawned,hr,hi,(aligned n _).1]
  exact Style.joined ((labeled n).near hn).1

theorem crossing_style (h : (p n).crossing x y u) (e : (p n).neighbors x y u) :
    style (n+1) x = Style.middle true ∧ style (n+1) y = Style.middle false := by
  have hx := apex_style (x := x) (y := y) h.1 h.2.2.1 h.2.2.2.1
  have hy := ((labeled n).contact e).2.2.2.2
  rw [hx] at hy
  exact ⟨hx,hy.resolve_left (by decide)⟩

end CFMPA.Quant.Physical
