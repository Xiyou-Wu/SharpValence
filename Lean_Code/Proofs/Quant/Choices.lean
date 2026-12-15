import Lean_Code.Proofs.Cover.Throughput

/-! R2 §5. A finite list law retains every walk with its multiplicity.
Each occurrence, including a repeated edge, receives a separate choice.
The branch weights are products, with no merging of coincident walks. -/
noncomputable section
namespace CFMPA.Quant.Physical.Law
open CFMPA.Cover Finset
open scoped Classical
attribute [local instance] Flow.finite

variable {A B V : Type}
abbrev Dist (A : Type) := List (ℝ × List A)

def avg (μ : Dist A) (f : List A → ℝ) :=
  (μ.map fun q => q.1 * f q.2).sum

def val (g : A → ℝ) (xs : List A) := (xs.map g).sum

def scale (a : ℝ) (g : List A → List B) (μ : Dist A) : Dist B :=
  μ.map fun q => (a * q.1,g q.2)

theorem avg_scale (a : ℝ) (g : List A → List B) (μ : Dist A) (f : List B → ℝ) :
    avg (scale a g μ) f = a * avg μ (fun xs => f (g xs)) := by
  simp only [avg,scale,List.map_map,Function.comp_def,mul_assoc]
  exact List.sum_map_mul_left μ (fun q => q.1 * f (g q.2)) a

theorem avg_bind (L : List A) (F : A → Dist B) (f : List B → ℝ) :
    avg (L.flatMap F) f = (L.map fun x => avg (F x) f).sum := by
  induction L with
  | nil => simp [avg]
  | cons x L ih => simp [avg] at ih ⊢; rw [ih]

theorem avg_fin (S : Finset A) (F : A → Dist B) (f : List B → ℝ) :
    avg (S.toList.flatMap F) f = ∑ x ∈ S, avg (F x) f := by
  rw [avg_bind,← List.sum_toFinset _ S.nodup_toList,Finset.toList_toFinset]

theorem avg_plus (μ : Dist A) (f : List A → ℝ) (a : ℝ) :
    avg μ (fun xs => a + f xs) = avg μ (fun _ => 1) * a + avg μ f := by
  simp only [avg,mul_add,mul_one,List.sum_map_add]
  rw [List.sum_map_mul_right μ Prod.fst a]

variable (P : Flow V)

def choices (n : ℕ) (x : P.X n) := (P.fronts n).filter (fun y => P.parent n y = x)

theorem norm (n : ℕ) (x : P.X n) : ∑ y ∈ choices P n x, P.share n y = 1 := by
  simpa only [choices,Flow.fronts,Finset.filter_filter,Finset.sum_filter] using P.norm n x

def expand (n : ℕ) : List (P.X n) → Dist (P.X (n+1))
  | [] => [(1,[])]
  | x :: xs => (choices P n x).toList.flatMap fun y =>
      scale (P.share n y) (fun zs => y :: P.twin n y :: zs) (expand n xs)

theorem unit_expand (n : ℕ) (xs : List (P.X n)) :
    avg (expand P n xs) (fun _ => 1) = 1 := by
  induction xs with
  | nil => simp [avg,expand]
  | cons x xs ih =>
    rw [expand,avg_fin]
    simp only [avg_scale,ih,mul_one,norm]

def pull (n : ℕ) (g : P.X (n+1) → ℝ) (x : P.X n) :=
  ∑ y ∈ choices P n x, P.share n y * (g y + g (P.twin n y))

theorem gain (n : ℕ) (g : P.X (n+1) → ℝ) (xs : List (P.X n)) :
    avg (expand P n xs) (val g) = val (pull P n g) xs := by
  induction xs with
  | nil => simp [avg,expand,val]
  | cons x xs ih =>
    rw [expand,avg_fin]
    have eq (y : P.X (n+1)) (zs) :
        val g (y :: P.twin n y :: zs) = (g y + g (P.twin n y)) + val g zs := by
      simp [val,add_assoc]
    simp only [avg_scale,eq,avg_plus,unit_expand,ih,one_mul,mul_add,sum_add_distrib]
    rw [← sum_mul,norm,one_mul]
    simp [val,pull,mul_add,sum_add_distrib]

variable (w : P.Mass)

def roots : Dist (P.X 0) :=
  (univ.filter fun x => 0 < w 0 x).toList.map fun x => (w 0 x,[x])

def refineWalks (n : ℕ) (μ : Dist (P.X n)) : Dist (P.X (n+1)) :=
  μ.flatMap fun q => scale q.1 id (expand P n q.2)

def law : ∀ n : ℕ, Dist (P.X n) :=
  Nat.rec (roots P w) (fun n old => refineWalks P n old)

theorem avg_refine (n : ℕ) (f : List (P.X (n+1)) → ℝ) :
    avg (law P w (n+1)) f = avg (law P w n) (fun xs => avg (expand P n xs) f) := by
  change avg (refineWalks P n _) f = _
  rw [refineWalks,avg_bind]
  simp only [avg_scale,id_eq]
  rfl

theorem avg_root (h : P.Good w 0) (f : List (P.X 0) → ℝ) :
    avg (law P w 0) f = ∑ x, w 0 x * f [x] := by
  change avg (roots P w) f = _
  simp only [avg,roots,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  have he := le_antisymm (not_lt.mp fun he => hn (mem_filter.mpr ⟨hx,he⟩)) (h.1 0 x)
  rw [he,zero_mul]

theorem total (h : P.Good w 0) (n) :
    avg (law P w n) (fun _ => 1) = ∑ x, w 0 x := by
  induction n with
  | zero => simp [avg_root P w h]
  | succ n ih => rw [avg_refine]; simp only [unit_expand,ih]

theorem transition (h : P.Good w 0) (n) (g : P.X (n+1) → ℝ) :
    ∑ x, w n x * pull P n g x = ∑ y, w (n+1) y * g y := by
  rw [P.split_sum n (fun y => w (n+1) y * g y)]
  simp only [pull,choices,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,h.twin (Nat.zero_le n)]
  rw [h.2.2 n (Nat.zero_le _),← mul_assoc,mul_add]

theorem expectation (h : P.Good w 0) (n) (g : P.X n → ℝ) :
    avg (law P w n) (val g) = ∑ x, w n x * g x := by
  induction n with
  | zero => simp [avg_root P w h,val]
  | succ n ih =>
    rw [avg_refine]
    simp only [gain]
    rw [ih,transition P w h]

theorem count_val [DecidableEq B] (f : A → B) (b : B) (xs : List A) :
    ((xs.map f).count b : ℝ) = val (fun x => if f x = b then 1 else 0) xs := by
  induction xs with
  | nil => simp [val]
  | cons x xs ih =>
    simp only [List.map_cons,List.count_cons,Nat.cast_add,ih,beq_iff_eq]
    by_cases he : f x = b <;> simp [val,he,add_comm]

theorem observed [DecidableEq B] (h : P.Good w 0) (n) (f : P.X n → B) (b : B) :
    avg (law P w n) (fun xs => ((xs.map f).count b : ℝ)) =
      ∑ x, if f x = b then w n x else 0 := by
  simp only [count_val,expectation P w h,mul_ite,mul_zero,mul_one]

theorem occurrences (h : P.Good w 0) (n) (x : P.X n) :
    avg (law P w n) (fun xs => (xs.count x : ℝ)) = w n x := by
  simpa using observed P w h n id x

end CFMPA.Quant.Physical.Law
