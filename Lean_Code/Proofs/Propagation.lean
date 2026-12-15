import Lean_Code.Foundations.Geometry.Gram

/-! Continuation of strict positivity of a continuous symmetric, nonsingular
family. No eigenvalue choices or hypotheses on the boundary of the domain. -/
noncomputable section
namespace CFMPA
open Set Metric
private abbrev V := Fin 6 → ℝ
private abbrev Op := V →L[ℝ] V

theorem positive_open : IsOpen {J : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) |
    ∀ v, v ≠ 0 → 0 < ∑ i, v i * J v i} := by
  let S := sphere (0 : V) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let bad : Set (Op × S) := {p | (∑ i, p.2.val i * p.1 p.2.val i) ≤ 0}
  have c : IsClosed bad := by
    apply isClosed_le _ continuous_const
    have hc : Continuous (fun p : Op × S => p.1 p.2.val) :=
      continuous_fst.clm_apply continuous_snd.subtype_val
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_snd.subtype_val).mul
      ((continuous_apply i).comp hc)
  suffices eq : {J : Op | ∀ v, v ≠ 0 → 0 < ∑ i, v i * J v i} =
      (Prod.fst '' bad)ᶜ by
    rw [eq]
    exact (isClosedMap_fst_of_compactSpace bad c).isOpen_compl
  ext J
  constructor
  · rintro hj ⟨⟨A,u⟩,hu,rfl⟩
    have hn : u.val ≠ 0 := by
      intro e
      have hh : dist u.val 0 = 1 := u.property
      simp [e] at hh
    exact (hj u.val hn).not_ge hu
  · intro hj v hv
    by_contra! h
    let r : ℝ := ‖v‖⁻¹
    have hr : ‖r • v‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ r by unfold r; positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    let u : S := ⟨r • v, show dist (r • v) 0 = 1 by rw [dist_zero_right,hr]⟩
    apply hj
    refine ⟨(J,u),?_,rfl⟩
    change (∑ i, (r • v) i * J (r • v) i) ≤ 0
    rw [map_smul]
    convert mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

end CFMPA

namespace CFMPA
open Set

private theorem definite (A : Op)
    (hs : ∀ v w, (∑ i, v i * A w i) = ∑ i, w i * A v i)
    (hi : Function.Injective A)
    (hn : ∀ v, 0 ≤ ∑ i, v i * A v i)
    (v : V) (hv : v ≠ 0) : 0 < ∑ i, v i * A v i := by
  by_contra! h
  have zero := le_antisymm h (hn v)
  let w := A v
  let b := ∑ i, w i * A v i
  have hb : b ≠ 0 := by
    intro he
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => A v i * A v i)
      (fun i _ => mul_self_nonneg _)).mp he
    apply hv
    apply hi
    rw [map_zero]
    funext i
    exact mul_self_eq_zero.mp (e i (Finset.mem_univ _))
  let c := ∑ i, w i * A w i
  let t := -(c+1) / (2*b)
  have he : (∑ i, (t • v + w) i * A (t • v + w) i) =
      t^2 * (∑ i, v i * A v i) + t * (∑ i, v i * A w i) +
        t * (∑ i, w i * A v i) + c := by
    unfold c
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hh := hn (t • v + w)
  rw [he,zero,hs v w] at hh
  change 0 ≤ t^2 * 0 + t*b + t*b + c at hh
  have eq : t * (2*b) = -(c+1) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hb)
  linarith

theorem propagate (U : Set (Fin 6 → ℝ)) (h : IsPreconnected U)
    (J : (Fin 6 → ℝ) → ((Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)))
    (hc : ContinuousOn J U)
    (hs : ∀ L ∈ U, ∀ v w, (∑ i, v i * J L w i) = ∑ i, w i * J L v i)
    (hi : ∀ L ∈ U, Function.Injective (J L))
    (h0 : ∃ L ∈ U, ∀ v, v ≠ 0 → 0 < ∑ i, v i * J L v i) :
    ∀ L ∈ U, ∀ v, v ≠ 0 → 0 < ∑ i, v i * J L v i := by
  let pos : Set Op := {A | ∀ v, v ≠ 0 → 0 < ∑ i, v i * A v i}
  let neg : Set Op := {A | ∃ v, (∑ i, v i * A v i) < 0}
  have op : IsOpen neg := by
    unfold neg
    rw [setOf_exists]
    apply isOpen_iUnion
    intro v
    apply isOpen_lt _ continuous_const
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((continuous_apply i).comp
      (continuous_id.clm_apply continuous_const))
  have dis : Disjoint pos neg := by
    rw [Set.disjoint_left]
    rintro A ha ⟨v,hv⟩
    by_cases e : v = 0
    · simp [e] at hv
    · exact (ha v e).not_ge hv.le
  have sub : J '' U ⊆ pos ∪ neg := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hn : ∀ v, 0 ≤ ∑ i, v i * J x v i
    · exact Or.inl (definite _ (hs x hx) (hi x hx) hn)
    · push Not at hn
      exact Or.inr hn
  obtain ⟨x,hx,hp⟩ := h0
  have good := (h.image J hc).subset_left_of_subset_union positive_open op dis sub
    ⟨J x,⟨x,hx,rfl⟩,hp⟩
  exact fun L hL => good ⟨L,hL,rfl⟩

end CFMPA
