import Lean_Code.Foundations.Combinatorics.Expansion
import Lean_Code.Foundations.Combinatorics.Collar

/-! All old boundary edges and faces participate in the expansion. -/
noncomputable section
namespace CFMP7.Combinatorics.Expansion
open Ball Finset
open scoped Classical
variable {V U : Type} {D : Ball.Complex V}

theorem rim_of_embed (f : V ↪ U) {a b : U} (hh : rim (enlarge f D) a b) :
    ∃ x y, rim D x y ∧ a = f x ∧ b = f y := by
  obtain ⟨z,⟨ab,az,bz,_⟩,s,⟨hs,⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,⟨l,rfl⟩⟩,uniq⟩ := hh
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  refine ⟨u i,u j,?_,rfl,rfl⟩
  have hh : contains u (u i) (u j) := ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  refine ⟨u l,⟨fun h => ab (congrArg f h),fun h => az (congrArg f h),
    fun h => bz (congrArg f h),u,hu,hh,⟨l,rfl⟩⟩,u,⟨hu,hh,⟨l,rfl⟩⟩,?_⟩
  rintro w ⟨hw,hc,hz⟩
  have e := uniq _ ⟨in_enlarge f hw,(contains_embed f _ _ _).mpr hc,(mem_range_embed f).mpr hz⟩
  exact funext fun j => f.injective (congrFun e j)

variable [Fintype V]

def A (i : I D) := (axis i).choose
def B (i : I D) := (axis i).choose_spec.choose
theorem axis_data (i : I D) : rim D (A i) (B i) ∧ i.val = {A i,B i} :=
  (axis i).choose_spec.choose_spec

theorem once (i j : I D) (h : (A i = A j ∧ B i = B j) ∨ (A i = B j ∧ B i = A j)) :
    i = j := by
  apply Subtype.ext
  rw [(axis_data i).2,(axis_data j).2]
  ext u
  simp only [mem_insert,mem_singleton]
  grind

theorem cover {a b : V} (h : rim D a b) :
    (a = A (edgeIndex h) ∧ b = B (edgeIndex h)) ∨
    (a = B (edgeIndex h) ∧ b = A (edgeIndex h)) := by
  have e := (axis_data (edgeIndex h)).2
  have ha : a ∈ (edgeIndex h).val := mem_insert_self _ _
  have hb : b ∈ (edgeIndex h).val := mem_insert_of_mem (mem_singleton_self _)
  rw [e] at ha hb
  have ab := h.choose_spec.1.1
  simp only [mem_insert,mem_singleton] at ha hb
  grind

def Short (D : Ball.Complex V) := ∀ a b, rim D a b →
  ∃ x y k, k ≤ 2 ∧ Nonempty (AxisPath D a b x y k)

variable (sh : Short D) (deg : I D → ℕ) (high : ∀ i, 7 ≤ deg i)

def X (i : I D) := (sh _ _ (axis_data i).1).choose
def Y (i : I D) := (sh _ _ (axis_data i).1).choose_spec.choose
def K (i : I D) := (sh _ _ (axis_data i).1).choose_spec.choose_spec.choose

theorem path_data (i : I D) :
    K sh i ≤ 2 ∧ Nonempty (AxisPath D (A i) (B i) (X sh i) (Y sh i) (K sh i)) :=
  (sh _ _ (axis_data i).1).choose_spec.choose_spec.choose_spec
def path (i : I D) := Classical.choice (path_data sh i).2

include high in
def collar : Collar (enlarge (up D deg (K sh)) D) (F D) (I D) where
  r := roof D deg (K sh)
  a i := up D deg (K sh) (A i)
  b i := up D deg (K sh) (B i)
  x i := up D deg (K sh) (X sh i)
  y i := up D deg (K sh) (Y sh i)
  k := K sh
  p i := (path sh i).embed _
  short i := (path_data sh i).1
  once i j h := once _ _ (by simpa using h)
  f i := faceIndex (path sh i).left
  g i := faceIndex (path sh i).right
  left i := roof_base _ _ _ _
  right i := roof_base _ _ _ _
  degree := deg
  high := high
  L := L D deg (K sh)
  count := count D deg (K sh)
  fresh := fresh D deg (K sh)
  apart := apart D deg (K sh)
  separate := separate D deg (K sh)
  distinct := distinct D deg (K sh)

theorem full : (collar sh deg high).Full := by
  intro a b h
  obtain ⟨x,y,hxy,rfl,rfl⟩ := rim_of_embed _ h
  exact ⟨edgeIndex hxy,by simpa [collar] using cover hxy⟩

theorem used (old : ∀ x, Used D x) {E} (hd : (collar sh deg high).Done E) :
    ∀ w, Used E w := fun w => (hd.used _).mpr (complete _ _ _ old w)

end CFMP7.Combinatorics.Expansion

namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V U : Type} {D : Ball.Complex V}

theorem LongConstruction.enlarge (f : V ↪ U) (h : LongConstruction D) :
    LongConstruction (enlarge f D) := by
  induction h with
  | @single D t hb =>
    exact .single (t := f ∘ t) (by simp [Combinatorics.enlarge,hb])
  | @cap D E t a b c d prev hf fresh hb hr ih =>
    refine .cap ih (outer_embed f hf) (d := f d) ?_ (enlarge_insert f hb)
      (range_insert_embed f hr)
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    exact fun he => fresh u hu ((mem_range_embed f).mp he)
  | @hinge D E t k prev c chain allSeg fresh hb long ih =>
    refine .hinge ih (c.embed f) ?_ ?_ ?_ (enlarge_insert f hb) long
    · intro i
      obtain ⟨s,hs,hr⟩ := chain i
      exact ⟨_,in_enlarge f hs,by rw [c.embed_seg]; exact range_embed f hr⟩
    · intro s hs hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      obtain ⟨i,hi⟩ := allSeg u hu ((contains_embed f _ _ _).mp hh)
      exact ⟨i,by rw [c.embed_seg]; exact range_embed f hi⟩
    · intro s hs hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      exact fresh u hu ((contains_embed f _ _ _).mp hh)

namespace Expansion
variable [Fintype V] (sh : Short D) (deg : I D → ℕ) (high : ∀ i, 7 ≤ deg i)

theorem finish (h : OrientedConstruction D) (hl : LongConstruction D) (old : ∀ x, Used D x) :
    ∃ E, (collar sh deg high).Done E ∧ (∀ x, Used E x) ∧ Qualified E := by
  obtain ⟨E,he⟩ := (collar sh deg high).finish (h.enlarge _) (hl.enlarge _)
  have hu := used sh deg high old he
  exact ⟨E,he,hu,he.oriented.qualified hu⟩

end Expansion
end CFMP7.Combinatorics

