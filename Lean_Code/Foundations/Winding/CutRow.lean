import Lean_Code.Foundations.Winding.CutPath
import Lean_Code.Foundations.Winding.CutSum

namespace CFMP7.Winding.Cut
open Ball Spec Real
open scoped Classical
noncomputable section

private theorem slot : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∃ a : Pair, ((axes id a 0 = i ∧ axes id a 1 = j) ∨ (axes id a 0 = j ∧ axes id a 1 = i)) ∧
      ((axes id a 2 = k ∧ axes id a 3 = l) ∨ (axes id a 2 = l ∧ axes id a 3 = k)) := by
  decide

variable {V : Type} {D : Ball.Complex V} {t : Tet V} {p : V → V3} {h : V → ℝ}
  {x y : V} {f : V → V → ℝ}

theorem order_slot (t : Tet V) (σ : Equiv.Perm (Fin 4)) :
    ∃ a : Pair, ((axes t a 0 = t (σ 0) ∧ axes t a 1 = t (σ 1)) ∨
      (axes t a 0 = t (σ 1) ∧ axes t a 1 = t (σ 0))) ∧
      ((axes t a 2 = t (σ 2) ∧ axes t a 3 = t (σ 3)) ∨
      (axes t a 2 = t (σ 3) ∧ axes t a 3 = t (σ 2))) := by
  obtain ⟨a,hs,hk⟩ := slot (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  refine ⟨a,?_⟩
  rw [axes_comp t a]
  rcases hs with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rcases hk with ⟨h2,h3⟩|⟨h2,h3⟩ <;>
    simp [h0,h1,h2,h3]

theorem rev_inner (hi : inner D x y) : inner D y x := by
  unfold Ball.inner rim outer face contains at hi ⊢
  simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hi ⊢
  exact hi

variable [DecidableEq V]

def LocalShort (D : Ball.Complex V) (p : V → V3) :=
  ∀ t ∈ D.blocks, ∃ R, Concentric D t p R ∧ Routing D t ∧ Projection D t p R

theorem Extension.fixed_slot (ext : Extension D x y (cut p h x y) f)
    (hh : Flag p x h) (hp : Representative D p) (hxy : inner D x y) (hs : LocalShort D p)
    (ht : t ∈ D.blocks) (a : Pair)
    (ho : (axes t a 0 = x ∧ axes t a 1 = y) ∨ (axes t a 0 = y ∧ axes t a 1 = x)) :
    f (axes t a 2) (axes t a 3) = cut p h x y (axes t a 2) (axes t a 3) := by
  let v := axes t a
  have inj := Winding.axes_inj (D.simple _ ht) a
  by_cases hr : rim D (v 2) (v 3)
  · apply ext.fixed _ _ _ _ _ _ hr
    all_goals rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact inj.ne (by decide)
  have he : inner D (v 2) (v 3) :=
    ⟨inj.ne (by decide),⟨t,ht,axes_mem t a 2,axes_mem t a 3⟩,hr⟩
  have ht' : inner D (v 0) (v 1) := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hxy
    · exact rev_inner hxy
  have hi : Inside D t a.1 := by
    rcases a with ⟨i,b⟩
    cases b
    · exact ⟨ht',he⟩
    · exact ⟨he,ht'⟩
  obtain ⟨R,hR,hr',hd⟩ := hs t ht
  obtain ⟨γ,hf,hl⟩ := short_axis hr' hd a hi
  exact ext.agree hh hxy.1 hp hR ht a hi ho γ hf hl

variable [Fintype V]

theorem Extension.fixed_opposite (ext : Extension D x y (cut p h x y) f)
    (hh : Flag p x h) (hp : Representative D p) (hxy : inner D x y) (hs : LocalShort D p)
    (t : StarBlock D x y) :
    f (StarBlock.plus hxy.1 t).val (StarBlock.minus hxy.1 t).val =
      cut p h x y (StarBlock.plus hxy.1 t).val (StarBlock.minus hxy.1 t).val := by
  obtain ⟨a,ho,hr⟩ := order_slot t.val (StarBlock.perm hxy.1 t)
  rw [(t.ends hxy.1).2.1,(t.ends hxy.1).2.2] at ho
  have he := ext.fixed_slot hh hp hxy hs t.mem a ho
  rcases hr with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rw [h0,h1] at he
  · exact he
  · rw [ext.skew,cut_skew,neg_inj] at he; exact he

theorem Flag.inner_row (hh : Flag p x h) (hq : Qualified D)
    (hs : Relative.StarPaths D) (he : Relative.Exact D)
    (hp : Representative D p) (hshort : LocalShort D p)
    (e : ↥(neighbors D x)) (hxy : inner D x e.val) :
    row p h e =
      ∑ a, ∑ b, if outer D e.val b a ∧ ∃ t ∈ D.blocks, oriented t e.val b a then
        cut p h x e.val a b else 0 := by
  obtain ⟨f,ext⟩ := extend_cut hq hs he hp hxy hh
  have H := star_sum hq hxy f ext.skew ext.closed
  refine Eq.trans ?_ (H.trans ?_)
  · exact Finset.sum_congr rfl (fun t _ => (ext.fixed_opposite hh hp hxy hshort t).symm)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  next h =>
    obtain ⟨ho,_⟩ := h
    have hr : rim D a b := by
      refine ⟨e.val,?_⟩
      unfold outer face contains at ho ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
      exact ho
    have hne : ¬(a = x ∨ b = x) := by
      rintro (rfl|rfl)
      · apply hxy.2.2
        refine ⟨b,?_⟩
        unfold outer face contains at ho ⊢
        simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
        exact ho
      · apply hxy.2.2
        refine ⟨a,?_⟩
        unfold outer face contains at ho ⊢
        simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
        exact ho
    exact ext.fixed _ _ (not_or.mp hne).1 ho.1.2.1.symm (not_or.mp hne).2 ho.1.1.symm hr
  · rfl
end
end CFMP7.Winding.Cut

