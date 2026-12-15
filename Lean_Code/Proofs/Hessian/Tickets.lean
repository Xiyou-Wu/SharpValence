import Lean_Code.Proofs.Quant.Kernel

/-! R2 Lemma ch:real. Transfer the two finite tests to natural numbers at
fixed scale. Each instance is checked by reduction in the kernel. -/
noncomputable section
namespace CFMPA.Quant.Physical.Style
open Kind Finset

def offN (a b : Style) :=
  C (if a.kind = I then b.kind else a.kind)

def markN (a : Style) (u b : Bool) : Bool :=
  match a with
  | radial i => ((i == 0 && !u) || (i == 6 && u)) && b
  | cut v => (u == v) && !b
  | _ => false

def birth (a : Style) (b : Bool) (i : ℕ) :=
  if i = 0 ∨ i = a.last then
    let u := decide (i = a.last)
    if !b && a.openEnd u then middle true else outside u
  else
    let u := decide (i+1 = a.last)
    if markN a u b then cut u
    else if markN a u (!b) then free u
    else middle false

theorem birth_eq {a : Style} (b : Bool) (i : ℕ) :
    birth a b i = a.spawn b i := by
  have he (v b : Bool) : (markN a v b = true) ↔ a.mark v b := by
    cases a <;> simp [markN,mark,Omit]
  unfold birth spawn
  split_ifs <;> first | rfl | grind

def onN (a : Style) (r s : Bool) (i j : ℕ) :=
  if r = s then
    (if i = j then D (birth a r i).kind + (if r then 0 else 10000) else 0) +
    (if i+1 = j ∨ j+1 = i then offN (birth a r i) (birth a s j) else 0)
  else 0

def crossN (a b : Style) (u r s : Bool) (i j : ℕ) :=
  let l := tip a.last u
  let k := tip b.last (!u)
  if r = false ∧ s = false then
    (if i = l ∧ j = k then D J + 10000 else 0) +
    (if i = l ∧ (if !u then j+1=k else k+1=j) ∨ (if u then i+1=l else l+1=i) ∧ j = k
     then C J else 0)
  else 0

def totalN (a b : Style) (K : Bool → Bool → ℕ → ℕ → ℕ) :=
  ∑ r : Bool, ∑ i ∈ range (a.last+1), ∑ s : Bool, ∑ j ∈ range (b.last+1),
    a.value[i]?.getD 0 * b.value[j]?.getD 0 * K r s i j

theorem scaledN (a b : Style) (K : Bool → Bool → ℕ → ℕ → ℝ)
    (F : Bool → Bool → ℕ → ℕ → ℕ)
    (he : ∀ r s i j, K r s i j * 10000 = (F r s i j : ℝ)) :
    cost a b K * 10000 * a.value.sum * b.value.sum = (totalN a b F : ℝ) := by
    have ha : 0 < (a.value.sum:ℝ) := by exact_mod_cast (total a).1
    have hb : 0 < (b.value.sum:ℝ) := by exact_mod_cast (total b).1
    simp only [cost,totalN,sum_mul,Nat.cast_sum,Nat.cast_mul]
    refine sum_congr rfl fun r _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
    rw [← he,rate,rate]
    field_simp

theorem liftN (a b : Style) (K : Bool → Bool → ℕ → ℕ → ℝ)
    (F : Bool → Bool → ℕ → ℕ → ℕ) (n : ℕ)
    (he : ∀ r s i j, K r s i j * 10000 = (F r s i j : ℝ))
    (h : totalN a b F ≤ n * a.value.sum * b.value.sum) :
    cost a b K ≤ (n:ℝ)/10000 := by
  have ha : 0 < (a.value.sum:ℝ) := by exact_mod_cast (total a).1
  have hb : 0 < (b.value.sum:ℝ) := by exact_mod_cast (total b).1
  have eq := scaledN a b K F he
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10000), ← mul_le_mul_iff_left₀ ha,
    ← mul_le_mul_iff_left₀ hb,eq]
  exact_mod_cast h

theorem on_scale (a : Style) (r s : Bool) (i j : ℕ) :
    onRow a r s i j * 10000 = (onN a r s i j : ℝ) := by
    simp only [onRow,diag,off,onN,offN,birth_eq,Nat.cast_ite,Nat.cast_add,
      Nat.cast_zero,Nat.cast_ofNat]
    split_ifs <;> ring

theorem cross_scale (a b : Style) (u r s : Bool) (i j : ℕ) :
    across a b u r s i j * 10000 = (crossN a b u r s i j : ℝ) := by
    simp only [across,crossN,StepTo,diag,off,kind,Nat.cast_ite,Nat.cast_add,
      Nat.cast_zero,Nat.cast_ofNat]
    split_ifs <;> norm_num [D,C] <;> contradiction

set_option maxHeartbeats 1500000 in
theorem diag_bound (a : Style) (ha : a.ordinary) : cost a a (onRow a) ≤ a.diag := by
  apply liftN a a (onRow a) (onN a) (D a.kind)
  · exact on_scale a
  cases a with
  | angle | radial => exact False.elim ha
  | _ b => cases b <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem cross_bound (a b : Style) (u : Bool) (h : Compatible a b u) :
    cost a b (across a b u) ≤ off a b := by
  apply liftN a b (across a b u) (crossN a b u) (offN a b)
  · exact cross_scale a b u
  obtain ⟨ha,hb,hu,hv,he⟩ := h
  rcases he with rfl|rfl
  · cases b with
    | angle | radial => exact False.elim hb
    | _ v => cases v <;> cases u <;> first | exact False.elim (Bool.noConfusion (show false = true from hv)) | decide +kernel
  · cases a with
    | angle | radial => exact False.elim ha
    | _ v => cases v <;> cases u <;> first | exact False.elim (Bool.noConfusion (show false = true from hu)) | decide +kernel

end CFMPA.Quant.Physical.Style
