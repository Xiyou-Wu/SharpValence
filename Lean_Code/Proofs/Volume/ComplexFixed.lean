import Lean_Code.Proofs.Volume.ComplexPower

/-! R2 2258–2262. The complex power series on the closed unit disc
satisfies the slot-averaged equation by regrouping the Cauchy products. -/
noncomputable section
namespace CFMPA.Volume.Series.Disc
open CFMPA.Hessian CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global Set Filter Topology
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} {Y : Edge P → ℝ} {z : ℂ}

def sumW (P : Pairing T) (Y : Edge P → ℝ) (z : ℂ) (e : Edge P) :=
  ∑' k, (w P ψ Y k e : ℂ)*z^k

def arg (P : Pairing T) (Y : Edge P → ℝ) (z : ℂ) (t : T) : C6 :=
  fun i => let a := read P (t,i); z * (Y a : ℂ) * (sumW P Y z a)^2

def avg (P : Pairing T) (f : SlotAt T → ℂ) (e : Edge P) : ℂ :=
  (∑ s ∈ slots P e, f s) / degree P e

theorem avg_one_sub (P : Pairing T) (f : SlotAt T → ℂ) (e : Edge P) :
    avg P (fun s => 1-f s) e = 1 - avg P f e := by
  have he : (degree P e : ℂ) ≠ 0 := by exact_mod_cast (degree_pos P e).ne'
  simp only [avg,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,sub_div]
  rw [show (slots P e).card = degree P e from rfl,div_self he]

theorem summable (h : Small P ψ Y) (hz : ‖z‖ ≤ 1) (e) :
    Summable (fun k => ‖(w P ψ Y k e : ℂ)*z^k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ geo.summable
  intro k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (h k e)

theorem close_one (h : Small P ψ Y) (hz : ‖z‖ ≤ 1) (e) : ‖sumW P Y z e - 1‖ < 1/2 := by
  have hb (k) : ‖(w P ψ Y (k+1) e : ℂ)*z^(k+1)‖ ≤ (1/4:ℝ)^k * (1/4) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,← pow_succ]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (h _ e)
  have hs := geo.mul_right (1/4:ℝ)
  have he := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs.summable
  have ht := (norm_tsum_le_tsum_norm he).trans
    ((he.tsum_le_tsum hb hs.summable).trans hs.tsum_eq.le)
  rw [sumW,(summable h hz e).of_norm.tsum_eq_zero_add,w_zero,Complex.ofReal_one,pow_zero,mul_one,
    add_sub_cancel_left]
  exact ht.trans_lt (by norm_num)

theorem rows_sum (h : Small P ψ Y) (hz : ‖z‖ ≤ 1) (t : T) :
    HasSum (fun n => fun k => (rows P ψ Y t n k : ℂ) * z^deg n) (arg P Y z t) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [Finset.sum_apply]
  change HasSum (fun n => (rows P ψ Y t n i : ℂ) * z^deg n) (arg P Y z t i)
  let e := read P (t,i)
  have hs := summable h hz e
  have hw : HasSum (fun k => (w P ψ Y k e : ℂ)*z^k) (sumW P Y z e) := hs.of_norm.hasSum
  rw [arg,pow_two]
  refine ((hw.mul hw (hs.mul_norm hs).of_norm).mul_left (z * (Y e : ℂ))).congr_fun ?_
  intro n
  change ((Y e * (w P ψ Y n.1 e * w P ψ Y n.2 e) : ℝ) : ℂ) * z^deg n = _
  simp only [deg,Complex.ofReal_mul,pow_add,pow_one]
  ring

theorem ccollect {f : Ix → ℂ} {a : ℂ} (hf : HasSum f a) (hz : ∀ i : Ix, i.2.1 = 0 → f i = 0) :
    HasSum (fun n => ∑ i ∈ bucket n, f i) a := by
  refine (hf.tsum_fiberwise grade).congr_fun fun n => ?_
  rw [tsum_subtype]
  rw [tsum_eq_sum (s:=bucket n)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    symm
    exact Set.indicator_of_mem (show i ∈ grade ⁻¹' {n} from (mem_bucket.mp hi).2) f
  · intro i hi
    by_cases h : i ∈ grade ⁻¹' ({n}:Set ℕ)
    · rw [Set.indicator_of_mem h]
      exact hz i (Nat.eq_zero_of_not_pos fun hpos => hi (mem_bucket.mpr ⟨hpos,h⟩))
    exact Set.indicator_of_notMem h _

def cterm (P : Pairing T) (Y : Edge P → ℝ) (z : ℂ) (e : Edge P) (i : Ix) :=
  (term P ψ Y (w P ψ Y) i e : ℂ) * z^grade i

theorem cterm_eq (P : Pairing T) (Y : Edge P → ℝ) (z : ℂ) (e : Edge P) (i : Ix) :
    cterm P Y z e i = ((w P ψ Y i.1 e : ℂ) * z^i.1) *
      avg P (fun s => (ψ s.2 i.2.1 (fun t => rows P ψ Y s.1 (i.2.2 t)) : ℂ) * z^part i.2) e := by
  rw [cterm,term,Complex.ofReal_mul,avg,← Finset.sum_mul,mean,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_sum,show grade i = i.1+part i.2 from rfl,pow_add]
  unfold rows
  ring

theorem assemble (h : Small P ψ Y) (hz : ‖z‖ ≤ 1)
    {R : SlotAt T → ℂ}
    (hh : ∀ s : SlotAt T, HasSum (fun p : Words =>
      (ψ s.2 p.1 (fun t => rows P ψ Y s.1 (p.2 t)) : ℂ) * z^part p) (1-R s)) (e : Edge P) :
    sumW P Y z e * avg P R e = 1 := by
  have hw : HasSum (fun k => (w P ψ Y k e : ℂ)*z^k) (sumW P Y z e) :=
    (summable h hz e).of_norm.hasSum
  have hm : HasSum (fun p : Words => avg P (fun s =>
      (ψ s.2 p.1 (fun t => rows P ψ Y s.1 (p.2 t)) : ℂ) * z^part p) e)
      (avg P (fun s => 1-R s) e) :=
    (hasSum_sum (s:=slots P e) (fun s _ => hh s)).div_const _
  have H : HasSum (cterm P Y z e) (sumW P Y z e * avg P (fun s => 1-R s) e) :=
    (hw.mul hm (hw.summable.norm.mul_norm hm.summable.norm).of_norm).congr_fun (cterm_eq P Y z e)
  have hc := ccollect H (by
    rintro ⟨k,j,u⟩ hj
    change j = 0 at hj
    subst j
    simp [cterm,term,ψ_zero,mean])
  have hs : HasSum (fun k => (w P ψ Y k e : ℂ)*z^k)
      (1 + sumW P Y z e * avg P (fun s => 1-R s) e) := by
    refine ((hasSum_ite_eq (0:ℕ) (1:ℂ)).add hc).congr_fun fun k => ?_
    cases k with
    | zero =>
      have h0 : bucket 0 = ∅ := by ext i; simp [bucket,box]
      simp [h0]
    | succ k =>
      simp only [w_succ,Complex.ofReal_sum,Finset.sum_mul,Nat.succ_ne_zero,if_false,zero_add]
      exact Finset.sum_congr rfl fun i hi => by rw [cterm,(mem_bucket.mp hi).2]
  have he := hw.unique hs
  rw [avg_one_sub] at he
  linear_combination he

end CFMPA.Volume.Series.Disc

