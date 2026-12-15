import Lean_Code.Foundations.Combinatorics.Roof
import Lean_Code.Foundations.Combinatorics.SurfaceCard

/-! A finite vertex set for the next shell. Face tips are indexed by
unordered boundary faces. Private edge chains are indexed by unordered
boundary edges, with lengths computed from target and current valences. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset Winding.Radii
open scoped Classical
variable {V U : Type} {D : Ball.Complex V} {a b x y : V} {n : ℕ}

namespace AxisPath

def transported (f : V ↪ U) (p : AxisPath D a b x y n) :
    Hinge.Chain ![f a,f b,f x,f y] n where
  path := f ∘ p.c.path
  inj := f.injective.comp p.c.inj
  left_end := congrArg f p.c.left_end
  right_end := congrArg f p.c.right_end
  away i := ⟨f.injective.ne (p.c.away i).1,f.injective.ne (p.c.away i).2⟩
  axis := f.injective.ne p.c.axis

theorem transported_seg (f : V ↪ U) (p : AxisPath D a b x y n) (i : Fin (n+1)) :
    (p.transported f).seg i = f ∘ p.c.seg i := by
  funext j
  fin_cases j <;> rfl

def embed (f : V ↪ U) (p : AxisPath D a b x y n) :
    AxisPath (enlarge f D) (f a) (f b) (f x) (f y) n where
  c := p.transported f
  chain i := by
    obtain ⟨s,hs,hh⟩ := p.chain i
    exact ⟨_,in_enlarge f hs,by rw [p.transported_seg]; exact range_embed f hh⟩
  allSeg s hs hc := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨i,hi⟩ := p.allSeg u hu ((contains_embed f _ _ _).mp hc)
    exact ⟨i,by rw [p.transported_seg]; exact range_embed f hi⟩

end AxisPath

namespace Expansion
variable [Fintype V]

abbrev F (D : Ball.Complex V) := ↥(Count.bdry D)
abbrev I (D : Ball.Complex V) := ↥(univ.filter fun A : Finset V =>
  ∃ a b, rim D a b ∧ A = {a,b})

theorem tri (i : F D) : ∃ a b c, outer D a b c ∧ i.val = {a,b,c} := by
  obtain ⟨s,⟨hs,hf⟩,hu⟩ := Count.mem.mp i.property
  obtain ⟨_,h3⟩ := mem_powersetCard.mp hf
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp h3
  have hh : ({a,b,c} : Finset V) ⊆ Count.verts s := by
    rw [← e]
    exact (mem_powersetCard.mp hf).1
  have h : face D a b c := ⟨ab,ac,bc,s,hs,⟨Count.vmem.mp (hh (by simp)),
    Count.vmem.mp (hh (by simp))⟩,Count.vmem.mp (hh (by simp))⟩
  refine ⟨a,b,c,⟨h,s,⟨hs,?_⟩,?_⟩,e⟩
  · rw [← Count.tri h,← e]
    exact hf
  · rintro Vertices ⟨hw,hk⟩
    exact hu _ ⟨hw,by rw [e,Count.tri h]; exact hk⟩

theorem axis (i : I D) : ∃ a b, rim D a b ∧ i.val = {a,b} :=
  (mem_filter.mp i.property).2

def faceIndex {c} (h : outer D a b c) : F D := ⟨_,Count.outside h⟩
def edgeIndex (h : rim D a b) : I D :=
  ⟨{a,b},mem_filter.mpr ⟨mem_univ _,a,b,h,rfl⟩⟩

omit [Fintype V] in
theorem used_iff (f : V ↪ U) {u : U} : Used (enlarge f D) u ↔ ∃ x, Used D x ∧ f x = u := by
  constructor
  · rintro ⟨Vertices,hw,j,hj⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨_,⟨v,hv,j,rfl⟩,hj⟩
  rintro ⟨x,⟨v,hv,j,hj⟩,rfl⟩
  exact ⟨_,in_enlarge f hv,j,congrArg f hj⟩

variable (D) (deg k : I D → ℕ)

abbrev Vertices := V ⊕ F D ⊕ Σ i, Fin (deg i - (k i + 4))

def up : V ↪ Vertices D deg k := ⟨Sum.inl,Sum.inl_injective⟩
def tip (j : F D) : Vertices D deg k := .inr (.inl j)
def priv (i : I D) (j : Fin (deg i - (k i + 4))) : Vertices D deg k := .inr (.inr ⟨i,j⟩)
def L (i : I D) := List.ofFn (priv D deg k i)

theorem new_unused {u : Vertices D deg k} (hn : ∀ a, u ≠ up D deg k a) :
    ¬Used (enlarge (up D deg k) D) u := by
  rw [used_iff]
  rintro ⟨x,_,e⟩
  exact hn _ e.symm

theorem tip_unused (j : F D) : ¬Used (enlarge (up D deg k) D) (tip D deg k j) :=
  new_unused D deg k (fun _ => by simp [tip,up])

def fa (j : F D) := (tri j).choose
def fb (j : F D) := (tri j).choose_spec.choose
def fc (j : F D) := (tri j).choose_spec.choose_spec.choose

theorem face_data (j : F D) :
    outer D (fa D j) (fb D j) (fc D j) ∧ j.val = {fa D j,fb D j,fc D j} :=
  (tri j).choose_spec.choose_spec.choose_spec

theorem card_face (j : F D) : j.val.card = 3 := by
  obtain ⟨_,⟨_,hf⟩,_⟩ := Count.mem.mp j.property
  exact (mem_powersetCard.mp hf).2

theorem up_mem (j : F D) (x : V) :
    up D deg k x ∈ ({up D deg k (fa D j),up D deg k (fb D j),up D deg k (fc D j)} :
      Set (Vertices D deg k)) ↔ x ∈ j.val := by
  rw [(face_data D j).2]
  simp

def roof : Roof (enlarge (up D deg k) D) (F D) where
  a j := up D deg k (fa D j)
  b j := up D deg k (fb D j)
  c j := up D deg k (fc D j)
  d := tip D deg k
  face j := outer_embed _ (face_data D j).1
  once i j h := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (by rw [card_face D i,card_face D j])
    exact fun x hx => (up_mem D deg k j x).mp (h ((up_mem D deg k i x).mpr hx))
  injective := by
    intro i j h
    simpa [tip] using h
  fresh := tip_unused D deg k

theorem roof_base {a b c : V} (h : outer D a b c) :
    (roof D deg k).base (faceIndex h) = {up D deg k a,up D deg k b,up D deg k c} := by
  ext u
  cases u with
  | inl x =>
    change up D deg k x ∈ _ ↔ up D deg k x ∈ _
    rw [Roof.base,roof]
    dsimp only
    rw [up_mem]
    simp [faceIndex]
  | inr y => simp [Roof.base,roof,up]

theorem count (i : I D) : (L D deg k i).length = deg i - (k i + 4) := by simp [L]

theorem fresh (i : I D) (v) (hv : v ∈ L D deg k i) :
    ¬Used (enlarge (up D deg k) D) v := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact new_unused D deg k (fun _ => by simp [priv,up])

theorem apart (i : I D) (v) (hv : v ∈ L D deg k i) (j : F D) :
    v ≠ (roof D deg k).d j := by
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hv
  simp [priv,roof,tip]

theorem separate (i j : I D) (v) (hi : v ∈ L D deg k i) (hj : v ∈ L D deg k j) :
    i = j := by
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨m,e⟩ := List.mem_ofFn.mp hj
  exact (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj e))).symm

theorem distinct (i : I D) : (L D deg k i).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro l m e
  simpa [priv] using e

theorem complete (used : ∀ x, Used D x) (v : Vertices D deg k) :
    Used (enlarge (up D deg k) D) v ∨ (∃ j, v = (roof D deg k).d j) ∨
      ∃ i, v ∈ L D deg k i := by
  rcases v with x|j|⟨i,l⟩
  · exact .inl ((used_iff _).mpr ⟨x,used x,rfl⟩)
  · exact .inr (.inl ⟨j,rfl⟩)
  exact .inr (.inr ⟨i,List.mem_ofFn.mpr ⟨l,rfl⟩⟩)

end Expansion
end CFMP7.Combinatorics

