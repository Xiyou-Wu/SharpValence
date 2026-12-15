import Lean_Code.Foundations.Winding.RelativeChains
import Lean_Code.Foundations.Combinatorics.OrientedLink

/-! R1 §2. Pairing of opposite oriented face incidences. -/
noncomputable section
namespace CFMP7.Winding.Relative
open Ball Equiv Finset
open scoped Classical
variable {V : Type} {D : Ball.Complex V} {t : Tet V} {x y z : V}

theorem rotate (h : oriented t x y z) : oriented t y z x := by
  obtain ⟨σ,hs,hx,hy,hz⟩ := h
  refine ⟨σ * (swap 0 1 * swap 1 2), ?_, hy, hz, hx⟩
  rw [map_mul,map_mul,hs,Perm.sign_swap (by decide),Perm.sign_swap (by decide),
    neg_mul_neg,one_mul,one_mul]

private theorem fixed (g : Perm (Fin 4)) (hs : Perm.sign g = 1) (h0 : g 0 = 0)
    (h1 : g 1 = 1) : g 2 = 2 := by
  have h (x : Fin 4) (hx : x ≠ 0) (hy : x ≠ 1) : g x = 2 ∨ g x = 3 := by
    have a := g.injective.ne hx
    have b := g.injective.ne hy
    rw [h0] at a
    rw [h1] at b
    exact (by decide : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → i = 2 ∨ i = 3) (g x) a b
  rcases h 2 (by decide) (by decide) with a | a
  · exact a
  have b := (h 3 (by decide) (by decide)).resolve_right
    (fun c => g.injective.ne (by decide : (2:Fin 4) ≠ 3) (a.trans c.symm))
  have e : g = swap 2 3 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> first | exact h0 | exact h1 | exact a | exact b
  rw [e,Perm.sign_swap (by decide)] at hs
  exact False.elim ((by decide : (-1:ℤˣ) ≠ 1) hs)

theorem oriented_unique (ht : Function.Injective t) {w : V} (h : oriented t x y z)
    (g : oriented t x y w) : z = w := by
  obtain ⟨σ,hs,hx,hy,rfl⟩ := h
  obtain ⟨τ,hr,hx',hy',rfl⟩ := g
  have e := fixed (τ⁻¹ * σ) (by rw [map_mul,Perm.sign_inv,hs,hr,one_mul])
    (τ.symm_apply_eq.mpr (ht (hx.trans hx'.symm)))
    (τ.symm_apply_eq.mpr (ht (hy.trans hy'.symm)))
  exact congrArg t (τ.symm_apply_eq.mp e)

theorem oriented_face (ht : t ∈ D.blocks) (h : oriented t x y z) : face D x y z := by
  obtain ⟨σ,_,rfl,rfl,rfl⟩ := h
  exact ⟨(D.simple t ht).ne (σ.injective.ne (by decide)),
    (D.simple t ht).ne (σ.injective.ne (by decide)),
    (D.simple t ht).ne (σ.injective.ne (by decide)),t,ht,⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩

def contribution (t : Tet V) (x y z : V) : ℝ := if oriented t x y z then 1 else 0
def incidence (D : Ball.Complex V) (f : Tet V → ℝ) : Two V := fun x y z =>
  (∑ t ∈ D.blocks, f t * contribution t x y z) -
  (∑ t ∈ D.blocks, f t * contribution t y x z)

theorem incidence_alt (f : Tet V → ℝ) : Alt (incidence D f) := by
  have hc (t : Tet V) (x y z : V) : contribution t x y z = contribution t y z x := by
    simp only [contribution, show oriented t x y z ↔ oriented t y z x from
      ⟨rotate,fun h => rotate (rotate h)⟩]
  constructor
  · intro x y z
    unfold incidence
    simp only [hc _ x y z, hc _ z y x]
  · intro x y z
    simp only [incidence, neg_sub]

theorem incidence_mem {f : Tet V → ℝ} (h : incidence D f x y z ≠ 0) :
    ∃ t ∈ D.blocks, (oriented t x y z ∨ oriented t y x z) ∧ f t ≠ 0 := by
  by_contra! hh
  apply h
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro t ht
  by_cases e : f t = 0
  · simp [e]
  have hn := mt (hh t ht) e
  simp [contribution,not_or.mp hn]

theorem incidence_value [Fintype V] (hq : Qualified D)
    {f : Tet V → ℝ} (ht : t ∈ D.blocks) (h : oriented t x y z) :
    (∑ u ∈ D.blocks, f u * contribution u x y z) = f t := by
  rw [sum_eq_single_of_mem t ht]
  · simp [contribution,h]
  · intro u hu ne
    simp [contribution, hq.2.2.1 _ ht _ hu ne.symm _ _ _ h]

variable [Fintype V]

private theorem sum_contribution (ht : t ∈ D.blocks) (x y : V) :
    (∑ z, contribution t x y z) = if x ≠ y ∧ contains t x y then 1 else 0 := by
  split
  next h =>
    obtain ⟨z,hz,_⟩ := oriented_corner ht h.1 h.2
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · simp [contribution,hz]
    · intro w _ hw
      simp [contribution, show ¬oriented t x y w from fun h =>
        hw (oriented_unique (D.simple _ ht) h hz)]
  next h =>
    apply sum_eq_zero
    intro z _
    unfold contribution
    apply if_neg
    rintro ⟨σ,_,rfl,rfl,rfl⟩
    exact h ⟨(D.simple t ht).ne (σ.injective.ne (by decide)),⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem incidence_zero (D : Ball.Complex V) (f : Tet V → ℝ) (x y : V) :
    ∑ z, incidence D f x y z = 0 := by
  simp only [incidence, sum_sub_distrib, sub_eq_zero]
  rw [sum_comm, sum_comm (s := univ) (t := D.blocks)]
  apply sum_congr rfl
  intro t ht
  rw [← mul_sum,← mul_sum,sum_contribution ht,sum_contribution ht]
  unfold contains
  split_ifs <;> first | rfl | tauto

theorem inner_oriented (hq : Qualified D) (hf : face D x y z) (hn : ¬outer D x y z) :
    ∃ t ∈ D.blocks, oriented t x y z := by
  let a : ↥(link D x y) := ⟨z,mem_link.mpr hf⟩
  by_contra! h
  apply hn
  apply StarBlock.outer_missing hq hf.1 a
  left
  intro u hu
  apply h _ u.mem
  change oriented u.val x y a.val
  rw [← hu]
  exact u.pos hf.1

end CFMP7.Winding.Relative
