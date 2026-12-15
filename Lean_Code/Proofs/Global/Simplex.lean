import Lean_Code.Proofs.Global.GramPath
import Lean_Code.Proofs.Descent.Divergence
import Lean_Code.Proofs.Hessian.Response

/-! The compact simplex and its moving cuts. At most one cut excludes a
given simplex point, so one can separate the four moving boundaries. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian Set Filter Topology MeasureTheory
open scoped Classical

def simplex : Set Param := {p | ∀ k, 0 ≤ point p k}
def keep (A : Realization.Gram) (k : Idx) :=
  simplex ∩ {p | level (normal A (.inr k)) p ≤ 0}
def base : Set Slice := {y | (∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ 1}
def roof (y : Slice) := 1 - ∑ j, y j

theorem point_succ (p : Param) (i : Fin 3) : point p i.succ = p i := by
  fin_cases i <;> rfl

theorem point_zero (p : Param) : point p 0 = 1 - ∑ i, p i := by
  simp [point, Fin.sum_univ_succ]; ring

theorem simplex_iff (p : Param) :
    p ∈ simplex ↔ (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1 := by
  constructor
  · intro h
    exact ⟨fun j => point_succ p j ▸ h j.succ,sub_nonneg.mp ((point_zero p) ▸ h 0)⟩
  · intro h i
    induction i using Fin.cases with
    | zero => rw [point_zero]; exact sub_nonneg.mpr h.2
    | succ j => rw [point_succ]; exact h.1 j

theorem compact_simplex_aux {n : ℕ} :
    IsCompact {p : Fin n → ℝ | (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1} := by
  have hc : IsClosed {p : Fin n → ℝ | (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1} := by
    simp only [setOf_and,setOf_forall]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_le (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)) hc
  intro p hp
  exact ⟨hp.1,fun j => (Finset.single_le_sum (f := p) (fun k _ => hp.1 k)
    (Finset.mem_univ j)).trans hp.2⟩

theorem simplex_compact : IsCompact simplex := by
  rw [show simplex = {p : Param | (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1} from
    Set.ext (fun p => simplex_iff p)]
  exact compact_simplex_aux

theorem base_compact : IsCompact base := compact_simplex_aux
theorem roof_nonneg (y : Slice) (hy : y ∈ base) : 0 ≤ roof y := sub_nonneg.mpr hy.2
theorem roof_cont : Continuous roof := by unfold roof; fun_prop

theorem keep_compact (A : Realization.Gram) (k : Idx) : IsCompact (keep A k) :=
  simplex_compact.inter_right (isClosed_le (level_cont _) continuous_const)

theorem line_simplex (i : Fin 3) (y : Slice) (z : ℝ) :
    line i y z ∈ simplex ↔ y ∈ base ∧ z ∈ Icc 0 (roof y) := by
  rw [simplex_iff, Fin.sum_univ_succAbove _ i]
  simp only [line_i,line_other]
  constructor
  · rintro ⟨hp,hs⟩
    have hz : 0 ≤ z := by simpa using hp i
    exact ⟨⟨fun j => by simpa using hp (i.succAbove j),by linarith⟩,hz,by unfold roof; linarith⟩
  · rintro ⟨hy,hz,hz'⟩
    unfold roof at hz'
    refine ⟨?_,by linarith⟩
    intro k
    refine i.succAboveCases ?_ (fun j => ?_) k
    · simpa using hz
    · simpa using hy.1 j

theorem hit_once (A : Realization.Gram) {p : Param} (hp : p ∈ simplex) (k j : Idx)
    (hne : k ≠ j) (hk : 0 ≤ row A (point p) k) : row A (point p) j < 0 := by
  let x := point p
  have hsum : ∑ i, x i = 1 := point_total _
  have hx (i) : 0 ≤ x i := hp i
  have pair : x k + x j ≤ 1 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({k,j} : Finset Idx)) (f := x) (fun a _ _ => hx a)
    simpa [hne,hsum] using h
  have hb (i : Idx) : row A x i ≤ 2*x i - 1 := by
    calc
      _ ≤ ∑ j, ((if j = i then 2*x j else 0) - x j) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · subst j; rw [if_pos rfl,A.diag]; linarith
        rw [if_neg hj]
        linarith [mul_le_mul_of_nonneg_left (A.off i j (Ne.symm hj)).le (hx j)]
      _ = _ := by rw [Finset.sum_sub_distrib,hsum]; simp
  change 0 ≤ row A x k at hk
  have hk' : 0 < x k := by linarith [hb k]
  have hj : row A x j < 2*x j - 1 := by
    calc
      _ < ∑ i, ((if i = j then 2*x i else 0) - x i) := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases hi : i = j
          · subst i; rw [if_pos rfl,A.diag]; linarith
          rw [if_neg hi]
          linarith [mul_le_mul_of_nonneg_left (A.off j i (Ne.symm hi)).le (hx i)]
        · refine ⟨k,Finset.mem_univ _,?_⟩
          rw [if_neg hne]
          linarith [mul_lt_mul_of_pos_left (A.off j k hne.symm) hk']
      _ = _ := by rw [Finset.sum_sub_distrib,hsum]; simp
  change row A x j < 0
  linarith [hb k]

theorem retain_sum (A : Realization.Gram) (f : Param → ℝ) (p : Param) :
    (∑ k, (keep A k).indicator f p) =
      (region A).indicator f p + 3 * simplex.indicator f p := by
  by_cases hp : p ∈ simplex
  · rw [indicator_of_mem hp]
    by_cases hr : p ∈ region A
    · rw [indicator_of_mem hr]
      have h (k : Idx) : p ∈ keep A k := ⟨hp,hr.cut k⟩
      simp [indicator_of_mem (h _),Idx]; ring
    rw [indicator_of_notMem hr]
    obtain ⟨k,hk⟩ : ∃ k, 0 < row A (point p) k := by
      by_contra! h
      exact hr ⟨hp,point_total _,h⟩
    have he (j : Idx) : (keep A j).indicator f p = f p - (if j=k then f p else 0) := by
      by_cases hj : j = k
      · subst j
        have h : p ∉ keep A k := fun h => hk.not_ge h.2
        simp [indicator_of_notMem h]
      have h : p ∈ keep A j := ⟨hp,(hit_once A hp k j (Ne.symm hj) hk.le).le⟩
      simp [indicator_of_mem h,hj]
    simp [he,Finset.sum_sub_distrib,Idx]; ring
  · have h (k : Idx) : p ∉ keep A k := fun h => hp h.1
    have h' : p ∉ region A := fun h => hp h.nonneg
    simp [indicator_of_notMem (h _),indicator_of_notMem h',indicator_of_notMem hp]

theorem retain_integral (A : Realization.Gram) {f : Param → ℝ} (hf : Continuous f) :
    (∫ p in region A, f p) = (∑ k, ∫ p in keep A k, f p) - 3 * (∫ p in simplex, f p) := by
  have hi {s : Set Param} (hs : IsCompact s) : Integrable (s.indicator f) :=
    (hf.continuousOn.integrableOn_compact hs).integrable_indicator hs.measurableSet
  rw [eq_sub_iff_add_eq,← integral_indicator (region_compact A).measurableSet,
    ← integral_indicator simplex_compact.measurableSet,← integral_const_mul,
    ← integral_add (hi (region_compact A)) ((hi simplex_compact).const_mul _)]
  simp only [← retain_sum]
  rw [integral_finset_sum _ (f := fun k => (keep A k).indicator f)
    (fun k _ => hi (keep_compact A k))]
  exact Finset.sum_congr rfl fun k _ => integral_indicator (keep_compact A k).measurableSet

end CFMPA.Density.Flux
