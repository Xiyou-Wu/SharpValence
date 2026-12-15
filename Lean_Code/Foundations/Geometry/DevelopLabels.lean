import Lean_Code.Foundations.Combinatorics.Growing
import Lean_Code.Foundations.Winding.ShellPaths
import Lean_Code.Foundations.Geometry.DevelopStages

noncomputable section
namespace CFMP7.Combinatorics
open Flags Assembly Component Filter
open Realization (Idx)
open scoped Classical Topology

variable {T U : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
  {m : Marking R Q} {r : Relabel P (Glue.pairing Q)}

inductive AtFace (R : Pairing U) : U × Idx → U × Idx → Prop where
  | face (f : Face U) (i : Idx) (ne : i ≠ f.2) :
      AtFace R (f.1,i) ((R.mate f).1,Glue.transport R f i)

abbrev Vertex (R : Pairing U) := Quot (AtFace R)

def vertexOf (R : Pairing U) (u : U) (i : Idx) : Vertex R :=
  Quot.mk (AtFace R) (u,i)

def Window.FullFaces (W : Window m r) : Prop :=
  ∀ u ∈ W.seen, ∀ v ∈ W.seen, ∀ i : Idx, u ≠ v →
    (∀ j, j ≠ i → W.v u j ∈ Set.range (W.v v)) → (R.mate (u,i)).1 = v

namespace Growing
open Frame.Develop
abbrev Members (Q : Pairing T) (b : T) := {u : Sheet Q // idx u = b}

variable (g : Growing r) {b : T}

def localLabel (r : Relabel P (Glue.pairing Q)) (u : Sheet Q) (i : Idx) :=
  vertexOf (restricted Q) u (r.σ ((Component.mark Q).label u) i)

def Labels (r : Relabel P (Glue.pairing Q)) (b : T) :=
  Set.range (fun p : Members Q b × Idx => localLabel r p.1.val p.2)

def label (r : Relabel P (Glue.pairing Q)) (j : Members Q b) (i : Idx) : ↥(Labels r b) :=
  ⟨localLabel r j.val i,⟨(j,i),rfl⟩⟩

theorem label_onto (l : ↥(Labels r b)) : ∃ j k, label r j k = l := by
  obtain ⟨⟨j,k⟩,e⟩ := l.property
  exact ⟨j,k,Subtype.ext e⟩

instance [Fintype T] : Countable ↥(Labels r b) := by
  letI := Component.countable Q
  unfold Labels
  infer_instance

end Growing
end CFMP7.Combinatorics
