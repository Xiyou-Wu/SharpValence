import Lean_Code.Foundations.Descent.GenericSegment

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization Filter Topology
noncomputable section

/-- A finite family of full-dimensional cones filling all ordinary
facets fills the whole space. The segment may end in codimension two. -/
theorem cone_union {K : Type} [Finite K] [Nonempty K]
    (F : K → V4 ≃ₗ[ℝ] Vec) (A : K → Set Idx)
    (pair : ∀ k i, i ∈ A k → ∃ (j : K) (σ : Equiv.Perm Idx),
      (∀ l, l ∈ A k ↔ σ l ∈ A j) ∧ (∀ x, F k x i = 0 → ∀ l, F j x (σ l) = F k x l) ∧
        ∀ x, F k x i ≤ 0 → 0 ≤ F j x (σ i)) (y : V4) :
    ∃ k, ∀ i ∈ A k, 0 ≤ F k y i := by
  let k₀ := Classical.arbitrary K
  let U := {x : V4 | ∀ i, 0 < F k₀ x i}
  have cn (k : K) (i : Idx) : Continuous (fun x => F k x i) :=
    (continuous_apply i).comp (F k).toLinearMap.continuous_of_finiteDimensional
  have ho : IsOpen U := by
    rw [show U = ⋂ i, {x : V4 | 0 < F k₀ x i} by ext x; simp [U]]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (cn _ _))
  have ne : U.Nonempty := ⟨(F k₀).symm (fun _ => 1),by simp [U]⟩
  obtain ⟨x,hx,generic⟩ := generic_segment F ho ne y
  let S := ⋃ k, {z : V4 | ∀ i ∈ A k, 0 ≤ F k z i}
  have cl : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro k
    rw [show {z : V4 | ∀ i ∈ A k, 0 ≤ F k z i} =
      ⋂ i ∈ A k, {z : V4 | 0 ≤ F k z i} by ext z;simp]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_le continuous_const (cn _ i)))
  let z (t : ℝ) := (1-t) • x + t • y
  have cz : Continuous z := by unfold z; fun_prop
  have h0 : (0:ℝ) ∈ z ⁻¹' S := by
    refine Set.mem_iUnion.mpr ⟨k₀,?_⟩
    intro i _
    simpa [z] using (hx i).le
  have sub : Set.Icc (0:ℝ) 1 ⊆ z ⁻¹' S := by
    apply ((cl.preimage cz).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0
    rintro t ⟨ht,_,ht'⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show z t ∈ S from ht)
    change ∀ i ∈ A k, 0 ≤ F k (z t) i at hk
    have H (k : K) : ∀ᶠ u in 𝓝 t, ∀ l, 0 < F k (z t) l → 0 < F k (z u) l := by
      apply eventually_all.mpr
      intro l
      by_cases h : 0 < F k (z t) l
      · exact (((cn k l).comp cz).tendsto t).eventually (eventually_gt_nhds h) |>.mono
          fun _ hu _ => hu
      exact Eventually.of_forall (fun _ hu => (h hu).elim)
    apply nhdsWithin_le_nhds
    by_cases h : ∃ i ∈ A k, F k (z t) i = 0
    · obtain ⟨i,hi,he⟩ := h
      obtain ⟨j,σ,ha,hf,hs⟩ := pair k i hi
      have pos (l) (hl : l ∈ A k) (ne : i ≠ l) : 0 < F k (z t) l :=
        (hk l hl).lt_of_ne (Ne.symm (generic t ht' _ _ _ ne he))
      filter_upwards [H k,H j] with u hu hv
      rcases le_total 0 (F k (z u) i) with h|h
      · refine Set.mem_iUnion.mpr ⟨k,?_⟩
        intro l hl
        by_cases e : i = l
        · exact e ▸ h
        exact (hu l (pos l hl e)).le
      · refine Set.mem_iUnion.mpr ⟨j,?_⟩
        intro l hl
        obtain ⟨m,rfl⟩ := σ.surjective l
        by_cases e : i = m
        · exact e ▸ hs _ h
        exact (hv _ (by rw [hf _ he];exact pos m ((ha _).mpr hl) e)).le
    · push Not at h
      filter_upwards [H k] with u hu
      exact Set.mem_iUnion.mpr ⟨k,fun i hi => (hu i ((hk i hi).lt_of_ne (Ne.symm (h _ hi)))).le⟩
  have he : z 1 ∈ S := sub (Set.right_mem_Icc.mpr zero_le_one)
  rw [show z 1 = y by simp [z]] at he
  exact Set.mem_iUnion.mp he

end
end CFMP7.Descent.Rigidity
