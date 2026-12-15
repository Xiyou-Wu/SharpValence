import Lean_Code.Proofs.Cover.Sheets
import Lean_Code.Proofs.Cover.Exhaust

/-! R2 §3 lines 378–385. Each coded tetrahedron is an actual embedded
copy of the same truncated tetrahedron as in the quotient. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.Spec
open Set Function Truncated
open scoped Classical

abbrev Code := Idx ↪ ℕ

def extend (a : Code) (x : Model) : Point :=
  fun i => if h : i ∈ range a then x.val h.choose else 0

@[simp] theorem eval (a : Code) (x : Model) (i : Idx) : extend a x (a i) = x.val i := by
  have h : a i ∈ range a := ⟨i,rfl⟩
  rw [extend,dif_pos h,a.injective h.choose_spec]

theorem outside {a : Code} {i : ℕ} (h : i ∉ range a) (x : Model) : extend a x i = 0 := by
  rw [extend,dif_neg h]

theorem extend_mem (a : Code) (x : Model) : extend a x ∈ cell (range a) := by
  have hs : ∀ i, extend a x i ≠ 0 → i ∈ range a :=
    fun _ h => by_contra fun hn => h (outside hn x)
  refine ⟨⟨?_,Finset.univ.image a,fun i hi => ?_,?_⟩,hs⟩
  · intro i
    by_cases h : i ∈ range a
    · obtain ⟨j,rfl⟩ := h
      rw [eval]
      exact ⟨x.property.nonneg j, ((standard_block _).mp x.property).2.2 _⟩
    rw [outside h]
    norm_num
  · obtain ⟨j,rfl⟩ := hs i hi
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [Finset.sum_image a.injective.injOn]
    simp only [eval]
    exact x.property.total

theorem extend_cont (a : Code) : Continuous (extend a) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ range a
  · obtain ⟨j,rfl⟩ := h
    simp only [eval]
    exact (continuous_apply _).comp continuous_subtype_val
  simp only [outside h]
  exact continuous_const

theorem recover (a : Code) {y : Point} (h : y ∈ cell (range a)) : ∃ x, extend a x = y := by
  have hs : ∑ i, y (a i) = 1 := by
    rw [← Finset.sum_image a.injective.injOn]
    apply total h.1
    intro i hi
    obtain ⟨j,rfl⟩ := h.2 i hi
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let x : Model := ⟨y ∘ a,(standard_block _).mpr ⟨fun i => (h.1.1 _).1,hs,
    fun i => (h.1.1 _).2⟩⟩
  refine ⟨x,?_⟩
  funext i
  by_cases hi : i ∈ range a
  · obtain ⟨j,rfl⟩ := hi
    exact eval a x j
  rw [outside hi]
  exact (by_contra fun hn => hi (h.2 i hn)).symm

theorem transfer (a b : Code) (x y z : Model) (R : Finset ℝ)
    (e : extend a y = extend b z) (h : Near R x y) :
    ∃ x', extend b x' = extend a x ∧ Near R x' z := by
  have hh : extend a x ∈ cell (range b) := by
    refine ⟨(extend_mem a x).1,fun i hi => (extend_mem b z).2 _ ?_⟩
    obtain ⟨j,rfl⟩ := (extend_mem a x).2 i hi
    rw [eval] at hi
    rw [← e,eval]
    exact ((h j).1 hi).ne'
  obtain ⟨x',he⟩ := recover b hh
  refine ⟨x',he,fun i => ?_⟩
  rw [← eval b x' i,← eval b z i,he,← e]
  by_cases hi : b i ∈ range a
  · obtain ⟨j,hj⟩ := hi
    rw [← hj,eval,eval]
    exact h j
  rw [outside hi,outside hi]
  exact ⟨fun hf => (hf rfl).elim, fun _ _ hn => by
    rw [sub_self,abs_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr hn.symm)⟩

theorem extend_moved {a b : Code} (σ : Equiv.Perm Idx) (i : Idx)
    (h : ∀ j, j ≠ i → a j = b (σ j)) (x : Model) (hx : x.val i = 0) :
    extend b (moved σ x) = extend a x := by
  funext n
  by_cases hn : ∃ j, j ≠ i ∧ a j = n
  · obtain ⟨j,ne,rfl⟩ := hn
    rw [eval,h j ne,eval]
    simp [moved,move]
  have hr : extend a x n = 0 := by
    by_contra ne
    obtain ⟨j,rfl⟩ := (extend_mem a x).2 n ne
    exact hn ⟨j,fun ee => ne ((eval a x _).trans (ee.symm ▸ hx)),rfl⟩
  rw [hr]
  by_contra ne
  obtain ⟨k,rfl⟩ := (extend_mem b (moved σ x)).2 n ne
  obtain ⟨j,rfl⟩ := σ.surjective k
  refine hn ⟨j,?_,h j ?_⟩ <;> intro he <;> subst j <;> simp [moved,move,hx] at ne
end CFMPA.Cover.Charts
