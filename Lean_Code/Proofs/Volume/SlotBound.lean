import Lean_Code.Proofs.Volume.Recursion

/-! R2 2224–2258: counting measure on slots, degree measure on edges. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} [Fintype (Edge P)]

def mass (P : Pairing T) (e : Edge P) := (degree P e : ℝ)
abbrev EB (P : Pairing T) [Fintype (Edge P)] (Y : Edge P → ℝ) :=
  Dom (mass P) (mass P) Y
abbrev SB (P : Pairing T) [Fintype (Edge P)] (Y : Edge P → ℝ) :=
  Dom (fun _ : SlotAt T => 1) (mass P) Y

variable {Y : Edge P → ℝ} {k : ℕ} {c : ℝ}

theorem slot_one : SB P Y 0 1 (fun _ => 1) := by
  refine ⟨le_of_lt zero_lt_one, fun s e => if read P s = e then 1 else 0,
    by intros; dsimp; split <;> simp,by simp,?_,by simp⟩
  intro e
  simp only [one_mul,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

theorem slot_lift {f : Edge P → ℝ} (hf : EB P Y k c f) (hY : ∀ e, 0 ≤ Y e) :
    SB P Y k (6*c) (fun s => ‖pull P f s.1‖) := by
  obtain ⟨hc,M,hM,hr,ht,hu⟩ := hf
  let N (s : SlotAt T) e := ∑ i, M (read P (s.1,i)) e
  have hn (s : SlotAt T) (e) : 0 ≤ N s e := Finset.sum_nonneg fun _ _ => hM _ _
  refine ⟨by positivity,N,hn,?_,?_,?_⟩
  · intro s
    unfold N
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => hr (read P (s.1,i))
  · intro e
    simp only [one_mul,N,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
    rw [occurrences P (fun a => M a e),mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht e) (by norm_num)
  · intro s
    rw [abs_of_nonneg (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun e _ => mul_nonneg (hn s e) (pow_nonneg (hY e) k))).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine (hu _).trans (Finset.sum_le_sum fun e _ => ?_)
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f:=fun i => M (read P (s.1,i)) e)
        (fun _ _ => hM _ _) (Finset.mem_univ i)) (pow_nonneg (hY e) k)

theorem slot_average {f : SlotAt T → ℝ} (hf : SB P Y k c f) :
    EB P Y k c (mean P f) := by
  obtain ⟨hc,M,hM,hr,ht,hu⟩ := hf
  let N (a e : Edge P) := mean P (fun s => M s e) a
  refine ⟨hc,N,fun a e => div_nonneg (Finset.sum_nonneg fun s _ => hM s e)
    (deg_pos P a).le,?_,?_,?_⟩
  · intro a
    unfold N mean
    rw [← Finset.sum_div,Finset.sum_comm,div_le_iff₀ (deg_pos P a)]
    refine (Finset.sum_le_sum (s:=slots P a) fun s _ => hr s).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  · intro e
    have H (a : Edge P) : mass P a * N a e = ∑ s ∈ slots P a, M s e :=
      mul_div_cancel₀ _ (deg_pos P a).ne'
    simp_rw [H]
    rw [show (∑ a, ∑ s ∈ slots P a, M s e) = ∑ s, M s e from
      Finset.sum_fiberwise Finset.univ (read P) (fun s => M s e)]
    simpa only [one_mul] using ht e
  · intro a
    unfold mean N
    rw [abs_div,abs_of_pos (deg_pos P a)]
    simp only [mean,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun s _ => hu s)) (deg_pos P a).le

theorem slot_prod {I : Type} (s : Finset I) (b : I → ℝ) (n : I → ℕ)
    (f : I → SlotAt T → ℝ) (hY : ∀ e, 0 ≤ Y e)
    (h : ∀ i ∈ s, SB P Y (n i) (b i) (f i)) :
    SB P Y (∑ i ∈ s, n i) (∏ i ∈ s, 2 * b i) (fun a => ∏ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (slot_one (P:=P) (Y:=Y))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact Dom.mul (h i (by simp)) (ih fun l hl => h l (by simp [hl])) hY

end CFMPA.Volume.Series
