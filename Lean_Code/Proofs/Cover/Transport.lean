import Lean_Code.Proofs.Cover.Basic
import Lean_Code.Proofs.Cover.FrameSteps

/-! A flag with ordered endpoints determines a slot in the double cover by
the inverse sign of its four labels. Crossing either incident face corresponds
to one step along its orbit, forward or backward. -/
noncomputable section
namespace CFMPA.Cover.Ring
open CFMP7 CFMP7.Realization CFMP7.Spec Equiv
variable {T : Type} (P : Pairing T)

def onSheet (w : Frame T) : SlotAt (T × ℤˣ) :=
  ((w.1,(Perm.sign w.2)⁻¹),Glue.index (w.2 0) (w.2 1))

def through (w : Frame T) (i : Idx) : Frame T :=
  (P.mate w.1 i, P.label w.1 i * w.2 * swap 2 3)

theorem through_two (w : Frame T) : through P w (w.2 2) = step P w := rfl
theorem through_three (w : Frame T) : step P (through P w (w.2 3)) = w := by
  have H : through P w (w.2 3) = walkFace P (flip w) := by
    simp [through,walkFace,flip,mul_assoc]
  rw [H,step,walk_walk P _,flip_flip _]

theorem through_sheet (w : Frame T) (i : Idx) :
    onSheet (through P w i) =
      ((Q P).mate (onSheet w).1 i,
        Glue.index (P.label w.1 i (w.2 0)) (P.label w.1 i (w.2 1))) := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · dsimp only [onSheet,through,Q]
    rw [map_mul,map_mul,Perm.sign_swap (by decide),mul_inv_rev,mul_inv_rev]
    simp
  · change Glue.index (P.label w.1 i (w.2 (swap (2:Idx) 3 0)))
      (P.label w.1 i (w.2 (swap (2:Idx) 3 1))) = _
    rw [swap_apply_of_ne_of_ne (by decide) (by decide),
      swap_apply_of_ne_of_ne (by decide) (by decide)]

theorem incident (w : Frame T) {i : Idx} (a : w.2 0 ≠ i) (b : w.2 1 ≠ i) :
    w.2 2 = i ∨ w.2 3 = i := by
  obtain ⟨j,rfl⟩ := w.2.surjective i
  fin_cases j
  · exact (a rfl).elim
  · exact (b rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem through_orbit [Fintype T] (w : Frame T) {i : Idx} (a : w.2 0 ≠ i) (b : w.2 1 ≠ i) :
    orbit P (through P w i) = orbit P w := by
  rcases incident w a b with rfl|rfl
  · exact orbit_step P _
  · rw [← orbit_step P (through P w _),through_three]

theorem same_index {a b j k : Idx} (hab : a ≠ b) (hjk : j ≠ k)
    (h : Glue.index a b = Glue.index j k) : (a=j ∧ b=k) ∨ (a=k ∧ b=j) := by
  exact (by decide : ∀ a b j k : Idx, a ≠ b → j ≠ k → Glue.index a b = Glue.index j k →
    (a=j ∧ b=k) ∨ (a=k ∧ b=j)) a b j k hab hjk h

def badge (f : T → Idx → Idx → Bool) (w : Frame T) : Bool × Set (Frame T) :=
  (f w.1 (w.2 0) (w.2 1), orbit P w)

def tags (f : T → Idx → Idx → Bool) (u : SlotAt (T × ℤˣ)) : Set (Bool × Set (Frame T)) :=
  {z | ∃ w, onSheet w = u ∧ badge P f w = z}

variable [Fintype T] (f : T → Idx → Idx → Bool)
  (hf : ∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
    f t j k = f (P.mate t i) (P.label t i j) (P.label t i k))

include hf in
theorem tags_sub (u : T × ℤˣ) (i j k : Idx) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) :
    tags P f (u,Glue.index j k) ⊆
      tags P f ((Q P).mate u i,Glue.index ((Q P).label u i j) ((Q P).label u i k)) := by
  rintro _ ⟨w, hw, rfl⟩
  have ht := congrArg Prod.fst hw
  change (onSheet w).1 = u at ht
  subst u
  have ab := w.2.injective.ne (by decide : (0:Idx) ≠ 1)
  have hc := same_index ab jk (congrArg Prod.snd hw)
  have a : w.2 0 ≠ i := hc.elim (fun h => h.1 ▸ ji) (fun h => h.1 ▸ ki)
  have b : w.2 1 ≠ i := hc.elim (fun h => h.2 ▸ ki) (fun h => h.2 ▸ ji)
  refine ⟨through P w i, ?_, Prod.ext ?_ (through_orbit P w a b)⟩
  · rw [through_sheet]
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · rw [Glue.index_symm]
      rfl
  · change f (P.mate w.1 i) (P.label w.1 i (w.2 (swap (2:Idx) 3 0)))
      (P.label w.1 i (w.2 (swap (2:Idx) 3 1))) = _
    rw [swap_apply_of_ne_of_ne (by decide) (by decide),
      swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact (hf _ _ _ _ a b ab).symm

def edgeTags (hf : ∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
    f t j k = f (P.mate t i) (P.label t i j) (P.label t i k)) :
    Spec.Edge (Q P) → Set (Bool × Set (Frame T)) :=
  Quot.lift (tags P f) (by
    rintro _ _ ⟨u,i,j,k,ji,ki,jk⟩
    refine Set.Subset.antisymm (tags_sub P f hf u i j k ji ki jk) ?_
    have h := tags_sub P f hf ((Q P).mate u i) ((Q P).label u i i)
      ((Q P).label u i j) ((Q P).label u i k) (((Q P).label u i).injective.ne ji)
      (((Q P).label u i).injective.ne ki) (((Q P).label u i).injective.ne jk)
    rw [(Q P).reverse,(Q P).invLabel,symm_apply_apply,symm_apply_apply] at h
    exact h)

end CFMPA.Cover.Ring
