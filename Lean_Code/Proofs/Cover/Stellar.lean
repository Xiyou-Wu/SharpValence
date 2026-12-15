import Lean_Code.Proofs.Cover.Layers
import Lean_Code.Foundations.Combinatorics.PortBoundaryTips

/-! R2 §3 lines 354–358. Elementary stellar subdivisions of triangles and
of the full pair of triangles incident to an edge. All old vertices are
retained. In each move the new vertex is required to be globally fresh. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}

abbrev Surface (V : Type) := Set (Set V)
def outside (D : Ball.Complex V) : Surface V :=
  {t | ∃ a b c, outer D a b c ∧ t = {a,b,c}}
def fresh (S : Surface V) (v : V) := ∀ t ∈ S, v ∉ t
def avoids (S : Surface V) (x y : V) := ∀ t ∈ S, x ∈ t → y ∉ t
def fan (A : Set V) (z : V) : Surface V :=
  {t | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ t = {x,y,z}}
def pair (x y a b : V) : Surface V := {{x,y,a},{x,y,b}}
def chain (a b : V) (L : List V) : Surface V :=
  {t | ∃ x y, PortAdj L x y ∧ t ∈ pair x y a b}

inductive Refines : Surface V → Surface V → Prop
  | refl (S) : Refines S S
  | trans {S T U} : Refines S T → Refines T U → Refines S U
  | face (R : Surface V) (A : Set V) (z : V) (card : A.ncard = 3)
      (free : ∀ t ∈ R, ¬ A ⊆ t) (new : fresh R z) (away : z ∉ A) :
      Refines (R ∪ {A}) (R ∪ fan A z)
  | edge (R : Surface V) (x y a b z : V) (nd : [x,y,a,b].Nodup)
      (free : avoids R x y) (new : fresh R z) (away : z ∉ [x,y,a,b]) :
      Refines (R ∪ pair x y a b) (R ∪ (pair x z a b ∪ pair z y a b))

theorem pair_swap (x y a b : V) : pair y x a b = pair x y a b := by
  rw [pair,pair,insert_comm y x,insert_comm y x]

theorem split_diagonal (R : Surface V) (a b x y z : V)
    (nd : [a,b,x,y].Nodup) (free : avoids R a b) (new : fresh R z)
    (away : z ∉ [a,b,x,y]) :
    Refines (R ∪ pair a b x y) (R ∪ (pair x z a b ∪ pair z y a b)) := by
  have he : pair x z a b ∪ pair z y a b = pair a z x y ∪ pair z b x y := by
    ext t
    have H (a b c : V) : ({a,b,c} : Set V) = {c,b,a} := by ext; simp; tauto
    have G (a b c : V) : ({a,b,c} : Set V) = {b,c,a} := by ext; simp; tauto
    simp only [pair,mem_union,mem_insert_iff,mem_singleton_iff]
    rw [H x z a,G x z b,← G a z y,insert_comm z y,G y z b]
    tauto
  rw [he]
  exact .edge R a b x y z nd free new away

theorem chain_step (a b x y : V) (L : List V) :
    chain a b (x :: y :: L) = pair x y a b ∪ chain a b (y :: L) := by
  ext t
  constructor
  · rintro ⟨p,q,h,ht⟩
    rcases PortAdj.cons.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|adj
    · exact .inl ht
    · exact .inl (by rwa [pair_swap])
    exact .inr ⟨_,_,adj,ht⟩
  rintro (ht|⟨p,q,h,ht⟩)
  · exact ⟨x,y,PortAdj.cons.mpr (.inl ⟨rfl,rfl⟩),ht⟩
  exact ⟨p,q,PortAdj.cons.mpr (.inr (.inr h)),ht⟩

theorem chain_pair (a b x y : V) : chain a b [x,y] = pair x y a b := by
  have h : chain a b [y] = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨p,q,he,_⟩
    exact (he.ne (by simp)) ((List.mem_singleton.mp he.left).trans (List.mem_singleton.mp he.right).symm)
  rw [chain_step,h,union_empty]

theorem pair_mem {a b x y v : V} {t : Set V} (ht : t ∈ pair x y a b) (hv : v ∈ t) :
    v = x ∨ v = y ∨ v = a ∨ v = b := by
  rcases (show t = {x,y,a} ∨ t = {x,y,b} from ht) with rfl|rfl <;> simp at hv <;> tauto

end CFMPA.Cover.Stellar
