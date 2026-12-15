import Lean_Code.Proofs.Family.Construction
import Lean_Code.MainTheorem
import Lean_Code.Proofs.Cover.Converse
import Mathlib.Logic.Equiv.Fintype

/-! R2 §11, line 2618. Match whole blocks by their letters, with no
assumption that this permutation respects adjacency. The angle equations
can still be transported. Rigidity then identifies the two solutions. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 Spec Realization
variable {n : ℕ} [NeZero n] {w v : Word n}

theorem noReturn (w : Word n) : Review.NoReturn (pairing w) :=
  (Review.noReturn_iff_coherent _).mpr ((Cover.noFlip_iff_coherent _).mp
    (Cover.noFlip_of_orientable _ (orientable w)))

theorem family_main (w : Word n) (hn : 2 ≤ n) :
    ∃ L, Geometry (pairing w) L ∧ ∀ K, Equations (pairing w) K → K = L :=
  CFMPA.main _ (noReturn w) (seven w hn)

theorem weight_perm (h : weight w = weight v) :
    ∃ σ : Equiv.Perm (ZMod n), ∀ i, v (σ i) = w i := by
  let e : {i // w i = true} ≃ {i // v i = true} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h)
  refine ⟨e.extendSubtype,fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by_contra fun g => e.extendSubtype_not_mem i g h,e.extendSubtype_mem i⟩

def reedge (w v : Word n) : Spec.Edge (pairing w) ≃ Spec.Edge (pairing v) :=
  (twoEdges w).trans (twoEdges v).symm

def reorder (σ : Equiv.Perm (ZMod n)) : Equiv.Perm (Tet n) :=
  Equiv.prodCongr σ (Equiv.refl _)

def reorderSlot (σ : Equiv.Perm (ZMod n)) : Equiv.Perm (SlotAt (Tet n)) :=
  Equiv.prodCongr (reorder σ) (Equiv.refl _)

variable {σ : Equiv.Perm (ZMod n)} (hs : ∀ i, v (σ i) = w i)
include hs

theorem reedge_read (t : Tet n) (j : Fin 6) :
    reedge w v (read (pairing w) (t,j)) = read (pairing v) (reorder σ t,j) := by
  change ofBool v (short (w t.1) t.2 j) = read (pairing v) ((σ t.1,t.2),j)
  rw [read_formula,hs]

theorem reorder_slots (e : Spec.Edge (pairing w)) :
    slots (pairing v) (reedge w v e) =
      (slots (pairing w) e).map (reorderSlot σ).toEmbedding := by
  ext s
  obtain ⟨s,rfl⟩ := (reorderSlot σ).surjective s
  rw [← Equiv.toEmbedding_apply (reorderSlot σ),Finset.mem_map']
  simp only [slots, Finset.mem_filter, Finset.mem_univ,true_and]
  change read (pairing v) (reorder σ s.1, s.2) = _ ↔ _
  rw [← reedge_read hs, (reedge w v).injective.eq_iff]

theorem reorder_equations {K : Spec.Edge (pairing v) → ℝ} (hk : Equations (pairing v) K) :
    Equations (pairing w) (K ∘ reedge w v) := by
  refine ⟨fun e => hk.1 _,fun e => ?_⟩
  rw [← hk.2 (reedge w v e),reorder_slots hs,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s _
  change _ = dihedral (pairing v) (Real.cosh ∘ K) (reorder σ s.1,s.2)
  simp only [dihedral,localSix,Function.comp_apply,reedge_read hs]

omit hs in
theorem same_lengths (h : weight w = weight v) {L : Spec.Edge (pairing w) → ℝ}
    {K : Spec.Edge (pairing v) → ℝ} (g : Geometry (pairing w) L) (g' : Geometry (pairing v) K) :
    K ∘ reedge w v = L := by
  obtain ⟨τ,hτ⟩ := weight_perm h
  exact rigidity _ g (reorder_equations hτ (geometry_equations _ g'))

omit hs in
theorem same_shapes (h : weight w = weight v) {L : Spec.Edge (pairing w) → ℝ}
    {K : Spec.Edge (pairing v) → ℝ} (g : Geometry (pairing w) L) (g' : Geometry (pairing v) K)
    (a : ∀ e, 1 < (Real.cosh ∘ L) e) (b : ∀ e, 1 < (Real.cosh ∘ K) e) :
    ∃ τ : Equiv.Perm (Tet n), ∀ t,
      gramOf (edgeMap (pairing w)) (Real.cosh ∘ L) a t =
      gramOf (edgeMap (pairing v)) (Real.cosh ∘ K) b (τ t) := by
  obtain ⟨τ,hτ⟩ := weight_perm h
  have E := same_lengths h g g'
  subst L
  refine ⟨reorder τ,fun t => ?_⟩
  unfold gramOf
  congr 1
  funext i j
  simp only [Function.comp_apply,edgeMap,reedge_read hτ]

end CFMPA.Family
