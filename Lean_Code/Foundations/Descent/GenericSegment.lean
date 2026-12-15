import Lean_Code.Foundations.Descent.TileDeck

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization Filter Topology
noncomputable section

/-- A nonempty open set contains points avoiding every hyperplane
in a finite collection. -/
theorem avoid_finite {K : Type} (s : Finset K)
    (f : K → V4 →ₗ[ℝ] ℝ) (hf : ∀ i, ∃ v, f i v ≠ 0)
    {U : Set V4} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x,hx⟩ := hne; exact ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,hh⟩ := ih
    by_cases he : f i x = 0
    · obtain ⟨v,hv⟩ := hf i
      let g (t : ℝ) := x + t • v
      have g0 : g 0 = x := by simp [g]
      have cg : Continuous g := by unfold g;fun_prop
      have H : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : s, f j (g t) ≠ 0 := by
        apply eventually_all.mpr
        intro j
        have h : Continuous (fun t => f j (g t)) :=
          (f j).continuous_of_finiteDimensional.comp cg
        exact (h.tendsto 0).eventually (eventually_ne_nhds (by rw [g0]; exact hh _ j.property))
      have G : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ U := (cg.tendsto _).eventually (ho.mem_nhds (g0 ▸ hx))
      have R : ∀ᶠ t in 𝓝[>] (0:ℝ), (g t ∈ U ∧ ∀ j : s, f j (g t) ≠ 0) ∧ 0 < t :=
        ((G.and H).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      obtain ⟨t,⟨ht,hg⟩,hp⟩ := R.exists
      refine ⟨g t,ht,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|h
      · simp [g,he,hv,hp.ne']
      exact hg ⟨_,h⟩
    exact ⟨x,hx,fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h ▸ he) (hh j)⟩

private def avoidForm (F : V4 ≃ₗ[ℝ] Vec) (y : V4) (i j : Idx) : V4 →ₗ[ℝ] ℝ :=
  if i = j ∨ F y i = 0 then (LinearMap.proj i).comp F.toLinearMap else
    (F y i) • (LinearMap.proj j).comp F.toLinearMap -
    (F y j) • (LinearMap.proj i).comp F.toLinearMap

private theorem avoidForm_ne (F : V4 ≃ₗ[ℝ] Vec) (y : V4) (i j : Idx) :
    ∃ z, avoidForm F y i j z ≠ 0 := by
  by_cases h : i = j ∨ F y i = 0
  · exact ⟨F.symm (Pi.single i 1),by simp [avoidForm,h]⟩
  refine ⟨F.symm (Pi.single j 1),?_⟩
  simp [avoidForm,(not_or.mp h).1,(not_or.mp h).2]

theorem generic_segment {K : Type} [Finite K] (F : K → V4 ≃ₗ[ℝ] Vec)
    {U : Set V4} (ho : IsOpen U) (hne : U.Nonempty) (y : V4) :
    ∃ x ∈ U, ∀ t : ℝ, t < 1 → ∀ k i j, i ≠ j →
      F k ((1-t) • x + t • y) i = 0 → F k ((1-t) • x + t • y) j ≠ 0 := by
  letI := Fintype.ofFinite K
  let f (z : K × Idx × Idx) := avoidForm (F z.1) y z.2.1 z.2.2
  obtain ⟨x,hx,h⟩ := avoid_finite Finset.univ f (fun _ => avoidForm_ne _ _ _ _) ho hne
  refine ⟨x,hx,?_⟩
  intro t ht k i j ne hi hj
  apply h (k,i,j) (Finset.mem_univ _)
  have hs : 1-t ≠ 0 := (sub_pos.mpr ht).ne'
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi hj
  by_cases e : F k y i = 0
  · simp [f,avoidForm,e]
    exact (mul_eq_zero.mp (by simpa [e] using hi : (1-t) * F k x i = 0)).resolve_left hs
  · simp [f,avoidForm,ne,e]
    apply mul_left_cancel₀ hs
    linear_combination F k y i * hj - F k y j * hi

end
end CFMP7.Descent.Rigidity
