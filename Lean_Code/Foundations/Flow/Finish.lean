import Lean_Code.Foundations.Flow.Routing

namespace CFMP7.Flow
open CFMP7.Ball CFMP7.Annulus
noncomputable section

variable {V : Type} [DecidableEq V] {D : Complex V} {v : Tet V} {f : Split V} {B : Batch V}

abbrev Positive (B : Batch V) := {p : B.Path // 0 < B.w p}
def enumerate (B : Batch V) := (Fintype.equivFin (Positive B)).symm

def finish (f : Split V) (B : Batch V) : Split V :=
  ⟨f.x,f.y,Fintype.card (Positive B),fun k => B.tag (enumerate B k),
    fun k => B.mid (enumerate B k), fun k => B.w (enumerate B k)⟩

omit [DecidableEq V] in
theorem reindex_weight (h : ∀ p, 0 ≤ B.w p) (test : B.Path → ℝ) :
    (∑ k, B.w (enumerate B k) * test (enumerate B k)) = ∑ p, B.w p * test p := by
  calc
    _ = ∑ q : Positive B, B.w q * test q := Equiv.sum_comp (enumerate B) _
    _ = _ := by
      rw [← Finset.sum_subtype (p := fun p => 0 < B.w p)
        (Finset.univ.filter fun p => 0 < B.w p) (by simp) (fun p => B.w p * test p)]
      exact positive_only _ h _

theorem finish_mass (proc : Process D v f B) (t : Tag) :
    (∑ k, if (finish f B).tag k = t then (finish f B).w k else 0) = base (active D v) t := by
  simpa [finish, mul_ite] using
    (reindex_weight (B := B) proc.nonneg (fun p => if B.tag p = t then 1 else 0)).trans
      (by simpa [mul_ite] using proc.mass t :
        (∑ p, B.w p * if B.tag p = t then 1 else 0) = base (active D v) t)

theorem finish_through (proc : Process D v f B) :
    μ (finish f B) = through B.mid B.w := by
  funext i
  exact reindex_weight (B := B) proc.nonneg (fun p => ((B.mid p).count i : ℝ))

theorem finish_support (proc : Process D v f B) :
    inserted (finish f B) = support B.mid B.w \ old f := by
  have he : support (finish f B).mid (finish f B).w = support B.mid B.w := by
    ext i
    rw [← through_pos (finish f B).mid (finish f B).w (fun k => (enumerate B k).property.le),
      ← through_pos _ _ proc.nonneg]
    exact iff_of_eq (congrArg (fun m => 0 < m i) (finish_through proc))
  change support (finish f B).mid (finish f B).w \ old f = _
  rw [he]

structure SeedOK (D : Complex V) (v : Tet V) (f : Split V) : Prop where
  count : (old f).card = 10
  free : ∀ i ∈ old f, i ∉ Set.range v
  sx : ∀ j, face D (v 0) (v 1) (f.x j)
  sy : ∀ j, face D (v 2) (v 3) (f.y j)

def Frozen (D : Complex V) (v : Tet V) (B : Batch V) : Prop :=
  ∀ p, 0 < B.w p → (route v (B.tag p) (B.mid p)).IsChain (rim D)

theorem finish_valid (h : SeedOK D v f) (proc : Process D v f B) (hz : Frozen D v B) :
    Valid D v (finish f B) := by
  refine ⟨h.count, h.free, h.sx, h.sy, fun k => (enumerate B k).property, finish_mass proc,
    fun k => ?_, fun k => hz _ (enumerate B k).property⟩
  have ht := change_seed (f' := finish f B) (proc.built _ (enumerate B k).property) rfl
  change Refines D v (finish f B) (route v (B.tag (enumerate B k))
    (seed (finish f B) (B.tag (enumerate B k)))) _
  have hs : seed (finish f B) = seed f := by funext t; rcases t with i | (i|i) <;> rfl
  rw [hs]
  exact ht

theorem finish_paid (proc : Process D v f B) {b c : Fin 4 → Bool} {vs : List V}
    (hn : vs.Nodup) (he : vs.toFinset = support B.mid B.w \ old f)
    (ht : Trace (through B.mid B.w) (doubleSeed b c) vs) :
    Paid (finish f B) := by
  refine ⟨b,c,vs,hn, he.trans (finish_support proc).symm, ?_⟩
  rw [finish_through proc]
  exact ht

theorem routed_of_process (h : SeedOK D v f) (proc : Process D v f B) (hz : Frozen D v B)
    {b c : Fin 4 → Bool} {vs : List V} (hn : vs.Nodup)
    (he : vs.toFinset = support B.mid B.w \ old f)
    (ht : Trace (through B.mid B.w) (doubleSeed b c) vs) :
    ∃ g : Split V, Valid D v g ∧ Paid g ∧ Budget (inserted g) (μ g) := by
  have hp := finish_paid proc hn he ht
  exact ⟨_, finish_valid h proc hz, hp, paid_budget hp⟩

theorem seed_support (D : Complex V) (v : Tet V) (f : Split V) :
    support (first D v f).mid (first D v f).w \ old f = ∅ := by
  apply Finset.sdiff_eq_empty_iff_subset.mpr
  intro i hi
  obtain ⟨p,_,hm⟩ := (mem_support _ _ _).mp hi
  change i ∈ seed f p at hm
  rcases p with j | (j | j)
  · simp [seed] at hm
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hm.symm⟩))
  · simp [seed] at hm
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hm.symm⟩))
  · simp [seed] at hm

/-- No replacements. This includes the bare degree-seven double star
    as soon as its marked spokes and waists are shown to be rim edges. -/
theorem bare_star (h : SeedOK D v f) (hz : Frozen D v (first D v f)) :
    ∃ g : Split V, Valid D v g ∧ Paid g ∧ inserted g = ∅ := by
  have hp : Process D v f (first D v f) := .init
  refine ⟨_, finish_valid h hp hz, ?_, (finish_support hp).trans (seed_support D v f)⟩
  exact finish_paid hp List.nodup_nil (seed_support D v f).symm
    (.stop (doubleSeed (fun _ => false) (fun _ => false)))

end
end CFMP7.Flow
