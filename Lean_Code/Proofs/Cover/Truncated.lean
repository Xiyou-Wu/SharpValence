import Lean_Code.Proofs.Cover.Occurrences
import Lean_Code.Foundations.Geometry.Kernel

/-! R2 §3. Affine realization on coded vertices. All coordinates lie in
[0,2/3], the same truncation used by CFMP7.Kernel.standard. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Realization CFMP7.Spec
open scoped Classical
attribute [local instance] Stage.finite Stage.live

abbrev Point := ℕ → ℝ
def Coordinates (x : Point) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 2/3) ∧
  ∃ c : Finset ℕ, (∀ i, x i ≠ 0 → i ∈ c) ∧ ∑ i ∈ c, x i = 1

def cell (S : Set ℕ) : Set Point :=
  {x | Coordinates x ∧ ∀ i, x i ≠ 0 → i ∈ S}

def panel (S : Set ℕ) (v : ℕ) : Set Point := {x | x ∈ cell S ∧ x v = 2/3}

theorem total {x : Point} (hx : Coordinates x) {c : Finset ℕ} (hc : ∀ i, x i ≠ 0 → i ∈ c) :
    ∑ i ∈ c, x i = 1 := by
  obtain ⟨_,s,hs,eq⟩ := hx
  have H (a : Finset ℕ) (ha : ∀ i, x i ≠ 0 → i ∈ a) (sub : a ⊆ c ∪ s) :
      ∑ i ∈ a, x i = ∑ i ∈ c ∪ s, x i :=
    Finset.sum_subset sub (fun i _ h => by_contra fun he => h (ha i he))
  exact (H c hc Finset.subset_union_left).trans
    ((H s hs Finset.subset_union_right).symm.trans eq)

theorem pair_le {x : Point} (hx : Coordinates x) {v w : ℕ} (ne : v ≠ w) :
    x v + x w ≤ 1 := by
  obtain ⟨s,hs,_⟩ := hx.2
  have ht := total hx (c := {v,w} ∪ s) (fun i hi => Finset.mem_union_right _ (hs i hi))
  rw [← ht,← Finset.sum_pair ne]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun i _ _ => (hx.1 i).1)

theorem two_positive {x : Point} (hx : Coordinates x) :
    ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j := by
  obtain ⟨s,hs,he⟩ := hx.2
  have h : ∃ i, 0 < x i := by
    by_contra! h
    have hu := Finset.sum_nonpos (s := s) (f := x) (fun i _ => h i)
    linarith
  obtain ⟨i,hi⟩ := h
  by_contra! hn
  have eq : ∑ j ∈ s, x j = x i :=
    Finset.sum_eq_single i (fun j _ ne => le_antisymm (hn i j ne.symm hi) (hx.1 j).1)
      (fun hh => (hh (hs _ hi.ne')).elim)
  linarith [(hx.1 i).2]

theorem convex_cell (S : Set ℕ) : Convex ℝ (cell S) := by
  rintro x ⟨hx,hxs⟩ y ⟨hy,hys⟩ a b ha hb hab
  obtain ⟨s,hs,_⟩ := hx.2
  obtain ⟨t,ht,_⟩ := hy.2
  have nonzero (i) (hi : (a • x + b • y) i ≠ 0) : x i ≠ 0 ∨ y i ≠ 0 := by
    by_contra! hn
    simp [hn] at hi
  refine ⟨⟨fun i => ?_,s ∪ t,fun i hi => Finset.mem_union.mpr ((nonzero i hi).imp (hs i) (ht i)),?_⟩,
    fun i hi => (nonzero i hi).elim (hxs i) (hys i)⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1),
      (add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
        (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)).trans_eq (by rw [← add_mul,hab,one_mul])⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [total hx (fun i hi => Finset.mem_union_left _ (hs i hi)),
      total hy (fun i hi => Finset.mem_union_right _ (ht i hi)),mul_one,mul_one,hab]

theorem convex_panel (S : Set ℕ) (v : ℕ) : Convex ℝ (panel S v) := by
  rintro x ⟨hx,hxv⟩ y ⟨hy,hyv⟩ a b ha hb hab
  exact ⟨convex_cell S hx hy ha hb hab,by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hxv,hyv,← add_mul,hab,one_mul]⟩

def foot (v w : ℕ) : Point := fun i => if i = v then 2/3 else if i = w then 1/3 else 0

theorem foot_mem {S : Set ℕ} {v w : ℕ} (hv : v ∈ S) (hw : w ∈ S) (ne : v ≠ w) :
    foot v w ∈ panel S v := by
  have h (i) (hi : foot v w i ≠ 0) : i = v ∨ i = w := by
    by_contra! hn
    simp [foot,hn] at hi
  refine ⟨⟨⟨fun i => ?_,{v,w},fun i hi => by simpa using h i hi,?_⟩,?_⟩,by simp [foot]⟩
  · unfold foot
    split_ifs <;> norm_num
  · rw [Finset.sum_pair ne]
    norm_num [foot,ne.symm]
  · intro i hi
    rcases h i hi with rfl|rfl <;> assumption

variable {U : Type} [Fintype U] {A : Flags.Pairing U}
def support (src : Stage A) (b : Tet src.V) : Set ℕ := Set.range (src.code ∘ b)
def solid (src : Stage A) : Set Point :=
  {x | ∃ b ∈ src.ball.blocks, x ∈ cell (support src b)}
def K (s : Layers.Series A) : Set Point := ⋃ n, solid (s.stage n)
def vertices (s : Layers.Series A) : Set ℕ := ⋃ n, Set.range (s.stage n).code
def boundary (s : Layers.Series A) := {x | x ∈ K s ∧ ∃ v, x v = 2/3}

theorem solid_mono (s : Layers.Series A) : Monotone (fun n => solid (s.stage n)) := by
  apply monotone_nat_of_le_succ
  rintro n x ⟨b,hb,hx⟩
  let g := (s.next n).toLink
  refine ⟨_,g.mem hb,?_⟩
  have E : support (s.stage (n+1)) (g.inc ∘ b) = support (s.stage n) b :=
    congrArg Set.range (funext fun i => g.code (b i))
  rw [E]
  exact hx

end CFMPA.Cover.Truncated
