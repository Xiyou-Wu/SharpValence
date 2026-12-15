import Lean_Code.Proofs.Cover.Truncated
import Mathlib.Analysis.Convex.Contractible

/-! A continuous retraction of a truncated tetrahedron onto one attaching
hexagon (cap) or two attaching hexagons (hinge). The common edge ab can
absorb the transferred mass even with the 2/3 truncation on each vertex. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open scoped Classical
variable {a b c d : ℕ}

def amount (h : Bool) (x : Point) (c d : ℕ) :=
  if h then min (x c) (x d) else x d

def peel (h : Bool) (a b c d : ℕ) (x : Point) : Point :=
  let m := amount h x c d
  let t := if h then m + m else m
  let u := min (2/3 - x a) t
  fun i => if i = a then x a + u else if i = b then x b + (t-u)
    else if i = c then (if h then x c - m else x c)
    else if i = d then x d - m else x i

theorem peel_cont (h : Bool) (a b c d : ℕ) : Continuous (peel h a b c d) := by
  apply continuous_pi
  intro i
  simp only [peel,amount]
  split_ifs <;> fun_prop

theorem peel_fixed (h : Bool) {x : Point} (hx : Coordinates x) (hm : amount h x c d = 0) :
    peel h a b c d x = x := by
  have he : min (2/3 - x a) 0 = 0 := min_eq_right (sub_nonneg.mpr (hx.1 a).2)
  funext i
  simp only [peel,hm,add_zero,ite_self,he,sub_zero]
  split_ifs <;> subst_vars <;> rfl

theorem sum_four {x : Point} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∑ i ∈ ({a,b,c,d} : Finset ℕ), x i = x a + x b + x c + x d := by
  simp [ab,ac,ad,bc,bd,cd,add_assoc]

theorem four_iff (x : Point) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    x ∈ cell {a,b,c,d} ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 2/3) ∧
      x a + x b + x c + x d = 1 ∧ ∀ i, i ∉ ({a,b,c,d} : Set ℕ) → x i = 0 := by
  constructor
  · rintro ⟨hx,hs⟩
    refine ⟨hx.1,?_,fun i hi => by_contra fun he => hi (hs i he)⟩
    rw [← sum_four ab ac ad bc bd cd]
    exact total hx (fun i hi => by simpa using hs i hi)
  · rintro ⟨hx,he,hs⟩
    have H (i) (hi : x i ≠ 0) : i ∈ ({a,b,c,d} : Set ℕ) :=
      by_contra fun hn => hi (hs _ hn)
    refine ⟨⟨hx,{a,b,c,d},fun i hi => by simpa using H i hi,?_⟩,H⟩
    rwa [sum_four ab ac ad bc bd cd]

theorem peel_cell (h : Bool) {x : Point} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hx : x ∈ cell {a,b,c,d}) :
    peel h a b c d x ∈ cell {a,b,c,d} ∧
      (peel h a b c d x d = 0 ∨ (h = true ∧ peel h a b c d x c = 0)) := by
  obtain ⟨hn,hs,hoff⟩ := (four_iff _ ab ac ad bc bd cd).mp hx
  let m := amount h x c d
  let t := if h then m + m else m
  let u := min (2/3 - x a) t
  let y := peel h a b c d x
  have ya : y a = x a + u := by simp [y,peel,u,t,m]
  have yb : y b = x b + (t-u) := by simp [y,peel,u,t,m,ab.symm]
  have yc : y c = if h then x c - m else x c := by simp [y,peel,m,ac.symm,bc.symm]
  have yd : y d = x d - m := by simp [y,peel,m,ad.symm,bd.symm,cd.symm]
  have h0 : 0 ≤ m := by cases h <;> simp [m,amount,(hn c).1,(hn d).1]
  have hd : m ≤ x d := by cases h <;> simp [m,amount]
  have hc : h = true → m ≤ x c := by rintro rfl; simp [m,amount]
  have ht : 0 ≤ t ∧ t ≤ x c + x d := by
    unfold t
    split
    · constructor <;> linarith [hc ‹h = true›]
    · constructor <;> linarith [(hn c).1]
  have hu : 0 ≤ u ∧ u ≤ t ∧ u ≤ 2/3 - x a :=
    ⟨le_min (sub_nonneg.mpr (hn a).2) ht.1,min_le_right _ _,min_le_left _ _⟩
  have hv : t - u ≤ 2/3 - x b := by
    unfold u
    rcases le_total (2/3 - x a) t with l|l
    · rw [min_eq_left l];linarith
    · rw [min_eq_right l];linarith [(hn b).2]
  have off (i) (hi : i ∉ ({a,b,c,d} : Set ℕ)) : y i = 0 := by
    have H := hoff i hi
    simp at hi
    simp [y,peel,hi,H]
  change y ∈ _ ∧ (y d = 0 ∨ (h = true ∧ y c = 0))
  rw [four_iff _ ab ac ad bc bd cd,ya,yb,yc,yd]
  refine ⟨⟨?_,?_,off⟩,?_⟩
  · intro i
    by_cases hi : i ∈ ({a,b,c,d} : Set ℕ)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · rw [ya];constructor <;> linarith [(hn i).1]
      · rw [yb];constructor <;> linarith [(hn i).1]
      · rw [yc];split
        · constructor <;> linarith [hc ‹h = true›,(hn i).2]
        · exact hn i
      · rw [yd];constructor <;> linarith [(hn i).2]
    · rw [off i hi];norm_num
  · unfold t
    split <;> linarith
  · cases h
    · exact .inl (sub_self _)
    · change x d - min (x c) (x d) = 0 ∨ (true = true ∧ x c - min (x c) (x d) = 0)
      rcases le_total (x c) (x d) with l|l
      · exact .inr ⟨rfl,by rw [min_eq_left l,sub_self]⟩
      · exact .inl (by rw [min_eq_right l,sub_self])

end CFMPA.Cover.Truncated
