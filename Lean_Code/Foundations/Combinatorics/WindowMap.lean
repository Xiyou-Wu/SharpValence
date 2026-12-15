import Lean_Code.Foundations.Combinatorics.Monodromy
import Lean_Code.Foundations.Combinatorics.GrowingTower

/-! R1 §6. The abstract new tetrahedra need not be constructed inside
    the word quotient. The face labels and an unbranched connected
    development give embeddings of its finite windows. -/
noncomputable section
namespace CFMP7.Combinatorics
open Flags Development Component
open scoped Classical
variable {T U S : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
  {F : Pairing S} {m : Marking R Q} {p : Marking F Q} {r : Relabel P (Glue.pairing Q)}

theorem Marking.transport (n : Marking R F) (f : Face U) :
    Glue.transport R f = Glue.transport F (Prod.map n.label id f) := by
  have he : (R.mate f).2 = (F.mate (Prod.map n.label id f)).2 :=
    congrArg Prod.snd (n.mate f)
  unfold Glue.transport
  rw [n.perm,he]
  rfl

def Window.map [Nonempty U] (W : Window m r) (n : Marking R F)
    (inj : Function.Injective n.label) (eq : ∀ u, p.label (n.label u) = m.label u) :
    Window p r where
  l := W.l
  seen := n.label '' W.seen
  v := W.v ∘ Function.invFun n.label
  block := W.block ∘ Function.invFun n.label
  order := by
    rintro _ ⟨u,hu,rfl⟩
    simp only [Function.comp_apply,Function.leftInverse_invFun inj u,eq]
    exact W.order u hu
  mem := by
    rintro _ ⟨u,hu,rfl⟩
    simpa only [Function.comp_apply,Function.leftInverse_invFun inj u] using W.mem u hu
  allBlocks := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := W.allBlocks t ht
    exact ⟨_,⟨u,hu,rfl⟩,congrArg W.block (Function.leftInverse_invFun inj u)⟩
  unique := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    simp only [Function.comp_apply,Function.leftInverse_invFun inj u,
      Function.leftInverse_invFun inj v] at he
    exact congrArg n.label (W.unique hu hv he)

  across := by
    rintro ⟨x,i⟩ hx hy j hji
    change x ∈ n.label '' W.seen at hx
    obtain ⟨u,hu,rfl⟩ := hx
    have e : (F.mate (n.label u,i)).1 = n.label (R.mate (u,i)).1 :=
      congrArg Prod.fst (n.mate (u,i)).symm
    rw [e] at hy
    obtain ⟨v,hv,he⟩ := hy
    have hy : (R.mate (u,i)).1 ∈ W.seen := inj he ▸ hv
    simp only [Function.comp_apply,e,Function.leftInverse_invFun inj u,
      Function.leftInverse_invFun inj (R.mate (u,i)).1]
    have h := W.across (u,i) hu hy j hji
    rw [n.transport] at h
    exact h
  sameEdge := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ i j k d hn he hf
    simp only [Function.comp_apply,Function.leftInverse_invFun inj u,
      Function.leftInverse_invFun inj v] at he hf
    exact congrArg n.projEdge (W.sameEdge u hu v hv i j k d hn he hf)


variable [Fintype T]

structure Expansion (r : Relabel P (Glue.pairing Q)) (i : T) where
  U : Type
  R : Pairing U
  m : Marking R Q
  unbranched : m.Unbranched
  w : U → GroupOf Q
  cross : ∀ u j, w (R.mate (u,j)).1 = w u * gen Q (m.label u,j)
  W : ℕ → Window m r
  root : U
  base : m.label root = Gallery.anchor Q i
  start : w root = 1
  seed : root ∈ (W 0).seen
  keep : ∀ n, (W n).seen ⊆ (W (n+1)).seen
  add : ∀ n, ∀ u ∈ (W n).seen, ∀ j, (R.mate (u,j)).1 ∈ (W (n+1)).seen
  connected : ∀ u, Gallery R root u

namespace Expansion
variable {i : T} (s : Expansion r i)

def whole : Marking s.R (pairing Q) where
  label u := (s.m.label u,s.w u)
  mate f := Prod.ext (Prod.ext (congrArg (fun z : Face T => z.1) (s.m.mate f)) (s.cross f.1 f.2))
    (congrArg (fun z : Face T => z.2) (s.m.mate f))
  perm f := s.m.perm f

theorem selected (u : s.U) : Component.selected Q (s.whole.label u) := by
  have h := (s.connected u).map s.whole
  have ha := ((s.connected u).map s.m).same
  have hb : Gallery.anchor Q (s.m.label s.root) = Gallery.anchor Q i := by
    rw [s.base]
    exact (Gallery.anchored Q i).same
  change Gallery (pairing Q) (Gallery.anchor Q (s.m.label u),1) _
  rw [← ha,hb,← s.base,← s.start]
  exact h

def toSheet : Marking s.R (restricted Q) where
  label u := ⟨s.whole.label u,s.selected u⟩
  mate f := base_inj Q (s.whole.mate f)
  perm f := s.m.perm f

theorem inj : Function.Injective s.toSheet.label := by
  intro u v he
  exact no_extra_identifications s.m s.unbranched s.toSheet (fun _ => rfl)
    ((s.connected u).symm.trans (s.connected v)) he

def mapped (n : ℕ) : Window (Component.mark Q) r :=
  letI : Nonempty s.U := ⟨s.root⟩
  (s.W n).map s.toSheet s.inj (fun _ => rfl)

def growing (f : ∀ i, Expansion r i) : Growing r where
  w n i := (f i).mapped n
  seed i := ⟨(f i).toSheet.label (f i).root,⟨_,(f i).seed,rfl⟩,(f i).base⟩
  keep n i := Set.image_mono ((f i).keep n)
  add := by
    rintro n i _ ⟨u,hu,rfl⟩ j
    exact ⟨_,(f i).add n u hu j,congrArg Prod.fst ((f i).toSheet.mate (u,j))⟩

theorem canonical_exhaustion (f : ∀ i, Expansion r i) :
    ∃ x : (Assembly.canonical Q r).up.Exhaustion, (Assembly.canonical Q r).up.Sectors x :=
  ⟨(growing f).exhaustion,(growing f).sectors_full⟩

end Expansion

end CFMP7.Combinatorics

