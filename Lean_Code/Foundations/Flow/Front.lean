import Lean_Code.Foundations.Flow.Finish
import Lean_Code.Foundations.Flow.Examples

/-! Initial-layer instances of the actual marked routing problem. No
    replacement is needed at a bare double star. With four isolated
    interior waists the simultaneous expansion has exactly four inserted
    points; the ten old vertices are not among them. -/
namespace CFMP7.Flow
open CFMP7.Ball CFMP7.Annulus Finset
noncomputable section

variable {V : Type} [DecidableEq V] {D : Complex V} {v : Tet V} {f : Split V}

structure BoundarySpokes (D : Complex V) (v : Tet V) (f : Split V) : Prop where
  x : ∀ j, rim D (v 0) (f.x j) ∧ rim D (f.x j) (v 1)
  y : ∀ j, rim D (v 2) (f.y j) ∧ rim D (f.y j) (v 3)

theorem no_replacement (h : SeedOK D v f) (s : BoundarySpokes D v f)
    (hw : ∀ j, rim D (waist v j).1 (waist v j).2) :
    ∃ g : Split V, Valid D v g ∧ Paid g ∧ inserted g = ∅ := by
  apply bare_star h
  rintro (j | (j | j)) _
  · simpa [first, route, seed, Ball.ends] using s.x j
  · simpa [first, route, seed, Ball.ends] using s.y j
  · simpa [first, route, seed, Ball.ends] using hw j

structure PrivateWaists (D : Complex V) (v : Tet V) (f : Split V) (z : Fin 4 → V) : Prop where
  inj : Function.Injective z
  free : ∀ j, z j ∉ Set.range v
  fresh : ∀ j, z j ∉ old f
  int : ∀ j, inner D (waist v j).1 (waist v j).2
  tri : ∀ j, face D (waist v j).1 (waist v j).2 (z j)
  sides : ∀ j, rim D (waist v j).1 (z j) ∧ rim D (z j) (waist v j).2

def waistPlan (D : Complex V) (v : Tet V) (f : Split V) (z : Fin 4 → V) :
    Plan (first D v f).mid
  | .inl _, _ => .frozen
  | .inr (.inl _), _ => .frozen
  | .inr (.inr j), _ => .split .waist (fun _ => z j)

def front (D : Complex V) (v : Tet V) (f : Split V) (z : Fin 4 → V) :=
  expand (first D v f) (waistPlan D v f z)

variable {z : Fin 4 → V}

theorem PrivateWaists.process (h : PrivateWaists D v f z) :
    Process D v f (front D v f z) := by
  refine Process.step .init _ ?_
  rintro ⟨j | (j | j), p⟩ _
  · exact ⟨.keep,.keep⟩
  · exact ⟨.keep,.keep⟩
  · exact Allowed.via (h.int j) (h.tri j) (h.free j) (h.fresh j)

theorem PrivateWaists.stopped (h : PrivateWaists D v f z) (s : BoundarySpokes D v f) :
    Frozen D v (front D v f z) := by
  rintro ⟨j | (j | j), p⟩ _
  · change [v 0, f.x j, v 1].IsChain (rim D)
    simpa using s.x j
  · change [v 2, f.y j, v 3].IsChain (rim D)
    simpa using s.y j
  · change [(waist v j).1, z j, (waist v j).2].IsChain (rim D)
    simpa using h.sides j

theorem PrivateWaists.each (h : PrivateWaists D v f z) (j : Fin 4) :
    through (front D v f z).mid (front D v f z).w (z j) = 1/8 := by
  have act (k : Fin 4) : active D v k = true := by simp [active, h.int]
  have zero : through (first D v f).mid (first D v f).w (z j) = 0 := by
    refine sum_eq_zero fun p _ => ?_
    have he : z j ∉ (first D v f).mid p := by
      intro hi
      apply h.fresh j
      change z j ∈ seed f p at hi
      rcases p with k | (k | k)
      · simp [seed] at hi
        exact mem_union.mpr (.inl (mem_image.mpr ⟨k,mem_univ _,hi.symm⟩))
      · simp [seed] at hi
        exact mem_union.mpr (.inr (mem_image.mpr ⟨k,mem_univ _,hi.symm⟩))
      · simp [seed] at hi
    simp [List.count_eq_zero_of_not_mem he]
  unfold front expand
  dsimp only
  rw [new_through, zero, zero_add]
  simp [Fintype.sum_sum_type, first, seed, waistPlan, Gap.frozen_gain, Gap.split_gain,
    h.inj.eq_iff, Annulus.base, act, fraction_total]


theorem PrivateWaists.insertions (h : PrivateWaists D v f z) :
    support (front D v f z).mid (front D v f z).w \ old f = univ.image z := by
  ext i
  rw [mem_sdiff, mem_image]
  constructor
  · rintro ⟨hi,hf⟩
    obtain ⟨⟨j | (j | j), p⟩,_,ht⟩ := (mem_support _ _ _).mp hi
    · change i ∈ [f.x j] at ht
      have he := List.mem_singleton.mp ht
      exact (hf (mem_union.mpr (.inl (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)))).elim
    · change i ∈ [f.y j] at ht
      have he := List.mem_singleton.mp ht
      exact (hf (mem_union.mpr (.inr (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)))).elim
    · change i ∈ [z j] at ht
      exact ⟨j,mem_univ _,(List.mem_singleton.mp ht).symm⟩
  · rintro ⟨j,_,rfl⟩
    exact ⟨(through_pos _ _ h.process.nonneg _).mp (by rw [h.each]; norm_num), h.fresh j⟩

/-- All four interior waists split at their private points in the same
    expansion. This conclusion is at the marked Split interface. -/
theorem four_waists (seedOK : SeedOK D v f) (s : BoundarySpokes D v f)
    (h : PrivateWaists D v f z) :
    ∃ g : Split V, Valid D v g ∧ Paid g ∧ inserted g = univ.image z ∧
      (∀ j, μ g (z j) = 1/8) ∧ (∑ i ∈ inserted g, μ g i ^ 2) = 1/16 := by
  let g := finish f (front D v f z)
  have he : inserted g = univ.image z := (finish_support h.process).trans h.insertions
  have hw (j : Fin 4) : μ g (z j) = 1/8 := by
    unfold g
    rw [finish_through h.process, h.each]
  refine ⟨g,finish_valid seedOK h.process (h.stopped s),?_,he,hw,?_⟩
  · let l := (univ.image z).toList
    have hl : l.length = 4 := by simp [l, card_image_of_injective _ h.inj]
    refine ⟨fun _ => true, fun _ => true, l, nodup_toList _, by simp [l,he], ?_⟩
    apply Examples.four_trace l hl
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_toList.mp hi)
    exact hw j
  · rw [he, sum_image h.inj.injOn]
    norm_num [hw]

end
end CFMP7.Flow
