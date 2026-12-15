import Lean_Code.Foundations.Descent.LogCarpet

/-! R2. Signed telescoping along a compact subset of a line.
Count threshold crossings at levels omitted by the trace. -/
namespace CFMP7.Descent.LogDisk
open Set MeasureTheory
open scoped Classical
noncomputable section

structure Gaps {I : Type} (E : Set ℝ) (l r : I → ℝ) : Prop where
  compact : IsCompact E
  ordered : ∀ i, l i ≤ r i
  endpoints : ∀ i, l i < r i → l i ∈ E ∧ r i ∈ E
  avoid : ∀ i, Disjoint E (Ioo (l i) (r i))
  unique : ∀ i j, l i < r i → l i = l j → r i = r j → i = j
  complete : ∀ a ∈ E, ∀ b ∈ E, a < b → Disjoint E (Ioo a b) → ∃ i, l i = a ∧ r i = b

variable {I : Type} {E : Set ℝ} {l r : I → ℝ} {f : ℝ → ℝ} {a b y : ℝ}

def above (f : ℝ → ℝ) (y x : ℝ) : ℝ := if y < f x then 1 else 0


theorem Gaps.before (g : Gaps E l r) {i j : I} (hi : l i < r i) (hj : l j < r j)
    (ne : j ≠ i) (hn : ¬r j ≤ l i) : r i ≤ l j := by
  have he := Set.disjoint_left.mp (g.avoid i)
  have he' := Set.disjoint_left.mp (g.avoid j)
  obtain ⟨hl,hr⟩ := g.endpoints i hi
  obtain ⟨hl',hr'⟩ := g.endpoints j hj
  by_contra! h
  have el : l j = l i := by
    exact le_antisymm (le_of_not_gt fun hh => he hl' ⟨hh,h⟩)
      (le_of_not_gt fun hh => he' hl ⟨hh,lt_of_not_ge hn⟩)
  have er : r j = r i := by
    exact le_antisymm (le_of_not_gt fun hh => he' hr ⟨h,hh⟩)
      (le_of_not_gt fun hh => he hr' ⟨lt_of_not_ge hn,hh⟩)
  exact ne (g.unique _ _ hj el er)

theorem Gaps.jump (g : Gaps E l r) (ha : a ∈ E) (hb : b ∈ E)
    (hab : a ≤ b) (hf : ContinuousOn f E) (hy : y ∉ f '' E)
    (hne : above f y a ≠ above f y b) :
    ∃ i, a ≤ l i ∧ r i ≤ b ∧ above f y (l i) ≠ above f y (r i) := by
  let A := {x | x ∈ E ∧ f x ≤ y}
  let B := {x | x ∈ E ∧ y ≤ f x}
  have closedA : IsClosed A :=
    g.compact.isClosed.isClosed_le hf continuousOn_const
  have closedB : IsClosed B :=
    g.compact.isClosed.isClosed_le continuousOn_const hf
  have neq (x) (hx : x ∈ E) : f x ≠ y := fun h => hy ⟨x,hx,h⟩
  let S := if y < f a then A else B
  have hs : IsClosed S := by unfold S; split <;> assumption
  have hm (x) : x ∈ S ↔ x ∈ E ∧ above f y a ≠ above f y x := by
    unfold S A B above
    have := neq x
    split_ifs <;> simp only [mem_setOf_eq] <;> grind
  have hnon : (Icc a b ∩ S).Nonempty := ⟨b,⟨hab,le_rfl⟩,(hm _).mpr ⟨hb,hne⟩⟩
  obtain ⟨z,⟨⟨haz,hzb⟩,hz⟩,hmin⟩ := (isCompact_Icc.inter_right hs).exists_isLeast hnon
  obtain ⟨hz,hz'⟩ := (hm _).mp hz
  let T := if y < f a then B else A
  have ht : IsClosed T := by unfold T; split <;> assumption
  have mt (x) : x ∈ T ↔ x ∈ E ∧ above f y a = above f y x := by
    unfold T A B above
    have := neq x
    split_ifs <;> simp only [mem_setOf_eq] <;> grind
  have hnon' : (Icc a z ∩ T).Nonempty := ⟨a,⟨le_rfl,haz⟩,(mt _).mpr ⟨ha,rfl⟩⟩
  obtain ⟨w,⟨⟨haw,hwz⟩,hw⟩,hmax⟩ := (isCompact_Icc.inter_right ht).exists_isGreatest hnon'
  obtain ⟨hw,hw'⟩ := (mt _).mp hw
  have lt : w < z := hwz.lt_of_ne (by rintro rfl; contradiction)
  have hd : Disjoint E (Ioo w z) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have hax := haw.trans hx'.1.le
    by_cases h : above f y a = above f y x
    · exact hx'.1.not_ge (hmax (show x ∈ Icc a z ∩ T from
        ⟨⟨hax,hx'.2.le⟩,(mt _).mpr ⟨hx,h⟩⟩))
    exact hx'.2.not_ge (hmin (show x ∈ Icc a b ∩ S from
      ⟨⟨hax,hx'.2.le.trans hzb⟩,(hm _).mpr ⟨hx,h⟩⟩))
  obtain ⟨i,rfl,rfl⟩ := g.complete w hw z hz lt hd
  exact ⟨i,haw,hzb,fun hh => hz' (hw'.trans hh)⟩


theorem Gaps.telescope (g : Gaps E l r) (ha : a ∈ E) (hb : b ∈ E)
    (hab : a ≤ b) (hf : ContinuousOn f E) (hy : y ∉ f '' E)
    (F : Finset I) (hF : ∀ i, i ∈ F ↔ a ≤ l i ∧ r i ≤ b ∧
      above f y (l i) ≠ above f y (r i)) :
    ∑ i ∈ F, (above f y (r i) - above f y (l i)) = above f y b - above f y a := by
  induction F using Finset.strongInductionOn generalizing a with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · have eq : above f y a = above f y b := by
        by_contra hn
        obtain ⟨i,hi⟩ := g.jump ha hb hab hf hy hn
        exact Finset.notMem_empty _ (h ▸ (hF i).mpr hi)
      rw [h,Finset.sum_empty,eq,sub_self]
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image F l h
    obtain ⟨hl,hr,he⟩ := (hF i).mp hi
    have length (j) (hj : j ∈ F) : l j < r j := (g.ordered j).lt_of_ne
      (fun hh => ((hF j).mp hj).2.2 (congrArg (above f y) hh))
    obtain ⟨hx,hz⟩ := g.endpoints i (length i hi)
    have eq : above f y a = above f y (l i) := by
      by_contra hn
      obtain ⟨j,hj,hj',hne⟩ := g.jump ha hx hl hf hy hn
      have hh := (hF j).mpr ⟨hj,hj'.trans ((g.ordered i).trans hr),hne⟩
      exact (length j hh).not_ge (hj'.trans (hmin j hh))
    have hg : ∀ j, j ∈ F.erase i ↔ r i ≤ l j ∧ r j ≤ b ∧
        above f y (l j) ≠ above f y (r j) := by
      intro j
      rw [Finset.mem_erase,hF]
      constructor
      · rintro ⟨hne,hj⟩
        have hj' := (hF j).mpr hj
        exact ⟨g.before (length i hi) (length j hj') hne
          ((hmin j hj').trans_lt (length j hj')).not_ge,hj.2⟩
      rintro ⟨hh,hj⟩
      exact ⟨by rintro rfl; exact (length _ hi).not_ge hh,hl.trans ((g.ordered i).trans hh),hj⟩
    rw [← Finset.sum_erase_add _ _ hi,ih _ (Finset.erase_ssubset hi) hz hr hg,eq]
    ring
