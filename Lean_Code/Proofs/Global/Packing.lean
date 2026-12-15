import Lean_Code.Proofs.Global.Transport

/-! A multiplicity comparison for finite families of straightened
hyperbolic pieces. Overlap and orientation reversal in the target are
allowed. In particular no orientation cover is needed for the estimate. -/
noncomputable section
namespace CFMPA.Density.Transport
open CFMP7 CFMP7.Realization Filter Topology MeasureTheory Real
open scoped Classical

variable {T U J : Type} [Fintype T] [Fintype U] [Fintype J]

structure Cover (A : U → Realization.Gram) (B : T → Realization.Gram) (J : Type) where
  src : J → U
  tgt : J → T
  piece : J → Set Param
  M : J → Mat
  meas : ∀ j, MeasurableSet (piece j)
  start : ∀ j, piece j ⊆ region (A (src j))
  finish : ∀ j, Set.MapsTo (chart (M j)) (piece j) (region (B (tgt j)))
  matched : ∀ j, Match (A (src j)) (B (tgt j)) (M j)
  unit : ∀ j, IsUnit (M j)
  fin : ∀ j, ∀ p ∈ piece j, mass (M j) p ≠ 0
  disjoint : ∀ u, ∀ᵐ p ∂(MeasureTheory.volume.restrict (region (A u))),
    ∀ i j, src i = u → src j = u → p ∈ piece i → p ∈ piece j → i = j
  onto : ∀ t, ∀ᵐ p ∂(MeasureTheory.volume.restrict (region (B t))),
    ∃ j, tgt j = t ∧ p ∈ chart (M j) '' piece j

variable {A : U → Realization.Gram} {B : T → Realization.Gram}

theorem piece_sum (G : T → Realization.Gram) (tag : J → T) (part : J → Set Param)
    (hs : ∀ j, MeasurableSet (part j)) (h : ∀ j, part j ⊆ region (G (tag j))) :
    (∑ j, ∫ p in part j, density (G (tag j)) p) =
      ∑ t, ∫ p in region (G t), ∑ j ∈ Finset.univ with tag j = t,
         (part j).indicator (density (G t)) p := by
  rw [← Finset.sum_fiberwise Finset.univ tag]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finset_sum _ (fun j _ => (density_integrable (G t)).indicator (hs j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he := (Finset.mem_filter.mp hj).2
  subst t
  rw [setIntegral_indicator (hs j),Set.inter_eq_self_of_subset_right (h j)]

omit [Fintype T] in
theorem source_le (C : Cover A B J) :
    (∑ j, ∫ p in C.piece j, density (A (C.src j)) p) ≤ ∑ u, Density.volume (A u) := by
  rw [piece_sum A C.src C.piece C.meas C.start]
  refine Finset.sum_le_sum fun u _ => ?_
  apply integral_mono_ae (integrable_finset_sum _
    (fun j _ => (density_integrable (A u)).indicator (C.meas j))) (density_integrable (A u))
  filter_upwards [C.disjoint u] with p hp
  by_cases he : ∃ i, C.src i = u ∧ p ∈ C.piece i
  · obtain ⟨i,hi,hi'⟩ := he
    rw [Finset.sum_eq_single i,Set.indicator_of_mem hi']
    · intro j hj hji
      exact Set.indicator_of_notMem (fun hj' =>
        hji (hp j i (Finset.mem_filter.mp hj).2 hi hj' hi')) _
    · simp [hi]
  rw [Finset.sum_eq_zero (fun j hj => Set.indicator_of_notMem
    (show p ∉ C.piece j from fun hh => he ⟨j,(Finset.mem_filter.mp hj).2,hh⟩) _)]
  exact div_nonneg (sqrt_nonneg _) (sq_nonneg _)

omit [Fintype U] in
theorem target_le (C : Cover A B J) :
    (∑ t, Density.volume (B t)) ≤
      ∑ j, ∫ p in chart (C.M j) '' C.piece j, density (B (C.tgt j)) p := by
  have hm (j) := image_meas (C.meas j) (C.unit j) (C.fin j)
  rw [piece_sum B C.tgt _ hm (fun j => (C.finish j).image_subset)]
  refine Finset.sum_le_sum fun t _ => ?_
  apply integral_mono_ae (density_integrable (B t)) (integrable_finset_sum _
    (fun j _ => (density_integrable (B t)).indicator (hm j)))
  filter_upwards [C.onto t] with p hp
  obtain ⟨i,hi,hp⟩ := hp
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Set.indicator_nonneg
    (fun _ _ => div_nonneg (sqrt_nonneg _) (sq_nonneg _)) p) (a := i) (by simp [hi]))
  rw [Set.indicator_of_mem hp]
  exact le_rfl

theorem compare (C : Cover A B J) :
    (∑ t, Density.volume (B t)) ≤ ∑ u, Density.volume (A u) := by
  apply (target_le C).trans
  exact le_trans (Finset.sum_le_sum (fun j _ =>
    (transport (C.matched j) (C.meas j) (C.unit j) (C.fin j)).le)) (source_le C)

theorem bound (C : Cover A B J) :
    (∑ t, Density.volume (B t)) ≤ Fintype.card U * Oct.v8 := by
  apply (compare C).trans
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => (volume_lt (A u)).le)

end CFMPA.Density.Transport
