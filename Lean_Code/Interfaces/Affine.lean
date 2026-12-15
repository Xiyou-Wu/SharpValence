import Lean_Code.Interfaces.Circuit
import Lean_Code.Interfaces.Expected

/-! R2 lines 54, 212. Input with only the three vertices of a paired face
specified. Each matching extends uniquely to a permutation of tetrahedral
labels. The extension sends the omitted vertex to the opposite omitted vertex.
The inverse matching is required only on the three vertices of a face. -/
namespace CFMPA.Review
open CFMP7 CFMP7.Spec CFMP7.Realization
open scoped Classical
abbrev FaceID (T : Type) := T × Idx
abbrev Corners {T : Type} (f : FaceID T) := { j : Idx // j ≠ f.2 }

structure FaceData (T : Type) where
  mate : FaceID T → FaceID T
  twice : Function.Involutive mate
  different : ∀ f, mate f ≠ f
  vertex : ∀ f, Corners f ≃ Corners (mate f)
  inverse : ∀ f j, (vertex (mate f) (vertex f j)).val = j.val

namespace FaceData
variable {T : Type} (D : FaceData T)

def send (f : FaceID T) (j : Idx) : Idx :=
  if h : j = f.2 then (D.mate f).2 else (D.vertex f ⟨j,h⟩).val

theorem omitted (f : FaceID T) : D.send f f.2 = (D.mate f).2 := by simp [send]

theorem on_face (f : FaceID T) (j : Corners f) :
    D.send f j.val = (D.vertex f j).val := by simp [send,j.property]

theorem undo (f : FaceID T) (j : Idx) : D.send (D.mate f) (D.send f j) = j := by
  by_cases h : j = f.2
  · rw [h, omitted, omitted, D.twice f]
  · have H := D.on_face f ⟨j,h⟩
    rw [show D.send f j = _ from H, on_face, D.inverse]

def perm (f : FaceID T) : Equiv.Perm Idx where
  toFun := D.send f
  invFun := D.send (D.mate f)
  left_inv := D.undo f
  right_inv j := by
    have H := D.undo (D.mate f) j
    rw [D.twice f] at H
    exact H

theorem unique (f : FaceID T) (g : Equiv.Perm Idx)
    (h : ∀ j : Corners f, g j.val = (D.vertex f j).val) : g = D.perm f := by
  apply Equiv.ext
  intro i
  change g i = D.send f i
  by_cases hi : i = f.2
  · rw [hi, omitted]
    by_contra ht
    obtain ⟨j,hj⟩ := (D.vertex f).surjective ⟨g f.2,ht⟩
    have E : g j.val = g f.2 := (h j).trans (congrArg Subtype.val hj)
    exact j.property (g.injective E)
  · exact (h ⟨i,hi⟩).trans (D.on_face f ⟨i,hi⟩).symm

def pairing : Pairing T where
  mate t i := (D.mate (t,i)).1
  label t i := D.perm (t,i)
  reverse t i := by
    change (D.mate ((D.mate (t,i)).1,D.send (t,i) (t,i).2)).1 = _
    rw [omitted, Prod.mk.eta,D.twice (t,i)]
  invLabel t i := by
    change D.perm ((D.mate (t,i)).1,D.send (t,i) (t,i).2) = _
    rw [omitted, Prod.mk.eta]
    exact Equiv.ext fun _ => rfl
  free t i := by
    change (D.mate (t,i)).1 ≠ t ∨ D.send (t,i) (t,i).2 ≠ i
    rw [omitted]
    by_contra! h
    exact D.different _ (Prod.ext h.1 h.2)

theorem agrees (t : T) (i : Idx) (j : Corners (t,i)) :
    D.pairing.label t i j.val = (D.vertex (t,i) j).val :=
  D.on_face _ j

theorem affine_on_face (t : T) (i : Idx) (x : Vec) (j : Corners (t,i)) :
    move (D.pairing.label t i) x (D.vertex (t,i) j).val = x j.val := by
  rw [← agrees]
  exact congrArg x ((D.pairing.label t i).symm_apply_apply _)

theorem affine_omitted (t : T) (i : Idx) (x : Vec) (hx : x i = 0) :
    move (D.pairing.label t i) x (D.mate (t,i)).2 = 0 := by
  have E : D.pairing.label t i i = (D.mate (t,i)).2 := D.omitted (t,i)
  rw [← E]
  exact (congrArg x ((D.pairing.label t i).symm_apply_apply _)).trans hx

/-- All occurrences are counted, including several in one tetrahedron. -/
theorem realizable_of_expected (h : Expected) [Fintype T] [Nonempty T]
    (returns : Circuit.FixesEnds D.pairing)
    (valence : ∀ e, 7 ≤ (Finset.univ.filter (fun s => read D.pairing s = e)).card) :
    ∃! L, Measured D.pairing L :=
  expected_implies_unique_geometry D.pairing h ((Circuit.fixesEnds_iff _).mp returns) valence

end FaceData
end CFMPA.Review

#print axioms CFMPA.Review.FaceData.unique
#print axioms CFMPA.Review.FaceData.affine_on_face
#print axioms CFMPA.Review.FaceData.affine_omitted
#print axioms CFMPA.Review.FaceData.realizable_of_expected
