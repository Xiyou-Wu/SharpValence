import Lean_Code.Proofs.Quant.Propagation
import Lean_Code.Proofs.Quant.Limit

/-! R2 (en:sum), including mixed products and the maximum estimate. -/
noncomputable section
namespace CFMPA.Quant.Rows
open Kind Filter
open scoped Topology

theorem dot_nonneg {us : List Spoke} (h : Good us) : 0 ≤ dot us := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  exact mul_nonneg (h.2 u hu).1 (h.2 u hu).2

theorem energy_nonneg (us : List Spoke) (h : ∀ u ∈ us, u.ok) :
    0 ≤ E false us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    obtain ⟨hx,hy⟩ := h u (by simp)
    rw [E]
    refine add_nonneg (add_nonneg ?_ ?_) (ih (fun v hv => h v (List.mem_cons_of_mem u hv)))
    · simp [Dq]; positivity
    cases us with
    | nil => exact le_rfl
    | cons v vs =>
      obtain ⟨hs,ht⟩ := h v (by simp)
      rw [next,Cq]
      positivity

def generation (xs : List (List Spoke)) : ℕ → List (List Spoke)
  | 0 => xs
  | n+1 => split (generation xs n)

def products (xs : List (List Spoke)) (n : ℕ) := throughput (generation xs n)

variable {m : ℝ} {xs : List (List Spoke)}

theorem generation_valid (h : Valid m xs) (n : ℕ) : Valid (m*0.46^n) (generation xs n) := by
  induction n with
  | zero => simpa [generation]
  | succ n ih =>
    rw [generation,pow_succ,← mul_assoc,mul_comm _ (0.46 : ℝ)]
    exact next_valid ih

theorem max_throughput (h : Valid m xs) (n : ℕ)
    (us : List Spoke) (hu : us ∈ generation xs n) (u : Spoke) (hv : u ∈ centerChild us) :
    Bounded (m*0.46^(n+1)) u := by
  rw [pow_succ,← mul_assoc,mul_comm _ (0.46 : ℝ)]
  exact (center_chain (generation_valid h n us hu)).2 u hv

theorem product_step (h : Valid m xs) (n : ℕ) :
    total (generation xs (n+1)) + products xs n ≤ total (generation xs n) :=
  family_bilinear _ (fun us hu => (generation_valid h n us hu).good)

theorem product_nonneg (h : Valid m xs) (n : ℕ) : 0 ≤ products xs n := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hr
  exact dot_nonneg (center_chain (generation_valid h n us hu)).good

theorem products_sum (h : Valid m xs) :
    Summable (products xs) ∧ (∑' n, products xs n) ≤ total xs ∧
    Tendsto (products xs) atTop (𝓝 0) := by
  refine infinite_energy (E := fun n => total (generation xs n)) (product_step h) ?_ (product_nonneg h)
  intro n
  apply List.sum_nonneg
  intro r hr
  obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hr
  exact energy_nonneg us (generation_valid h n us hu).good.2

end CFMPA.Quant.Rows
