import Lean_Code.Proofs.Volume.ComplexFixed

/-! R2 2258–2262, uniformly for |z|≤1. Both the complex extension of
1-H and the edge series converge absolutely, and the formal relation is
an actual equality on this disc. On real arguments H is unchanged. -/
noncomputable section
namespace CFMPA.Volume.Series.Disc
open CFMPA.Hessian CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global Set Filter Topology
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} {Y : Edge P → ℝ} {z : ℂ}

theorem extend_le {j : ℕ} (A : Form j) (u : C6) :
    ‖extend A (fun _ => u)‖ ≤ (6:ℝ)^j * (‖u‖^j * ‖A‖) := by
  have h (r : Fin j → Fin 6) :
      ‖(∏ t, u (r t)) * (A (fun t => Pi.single (r t) 1) : ℂ)‖ ≤ ‖u‖^j * ‖A‖ := by
    rw [norm_mul,Complex.norm_real,norm_prod]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · simpa using Finset.prod_le_prod (s:=Finset.univ) (fun _ _ => norm_nonneg _)
        (fun i _ => show ‖u (r i)‖ ≤ ‖u‖ from norm_le_pi_norm u _)
    have hm (i : Fin 6) : ‖(Pi.single i 1 : Six)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t => ?_
      by_cases he : t = i <;> simp [Pi.single_apply,he]
    refine (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun t _ => hm _)
  refine (norm_sum_le _ _).trans ?_
  simpa [Fintype.card_fun] using Finset.sum_le_sum (s:=Finset.univ) (fun r _ => h r)

theorem H_abs {D δ : ℝ} (hd : 0 < D) (hδ : 0 < δ) (hlt : D*δ < 1)
    (hp : ∀ i j, ‖ψ i j‖ ≤ D^j) (i : Fin 6) {u : C6} (hu : ‖u‖ ≤ δ/6) :
    Summable (fun j => ‖extend (ψ i j) (fun _ => u)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (mul_pos hd hδ).le hlt)
  intro j
  refine (extend_le _ _).trans ?_
  rw [show (D*δ)^j = (6:ℝ)^j*((δ/6)^j*D^j) by rw [← mul_pow,← mul_pow]; ring_nf]
  gcongr
  exact hp i j

theorem arg_bound [Fintype (Edge P)] (h : Small P ψ Y) (hz : ‖z‖ ≤ 1) (t : T) :
    ‖arg P Y z t‖ ≤ 4*‖Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let e := read P (t,i)
  have he : ‖sumW P Y z e‖ ≤ 2 := by
    have H := norm_sub_norm_le (sumW P Y z e) 1
    rw [norm_one] at H
    linarith only [H,close_one h hz e]
  change ‖z*(Y e:ℂ)*(sumW P Y z e)^2‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_real,norm_pow]
  calc
    _ ≤ 1 * ‖Y‖ * (2:ℝ)^2 := by gcongr; exact norm_le_pi_norm Y e
    _ = _ := by ring

structure DiscSolution (P : Pairing T) [Fintype (Edge P)] (Y : Edge P → ℝ) : Prop where
  real_extension : agrees (4*‖Y‖)
  absolute_H : ∀ i (u : C6), ‖u‖ ≤ 4*‖Y‖ → Summable (fun j => ‖extend (ψ i j) (fun _ => u)‖)
  absolute_W : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ e, Summable (fun k => ‖(w P ψ Y k e : ℂ)*z^k‖)
  window : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ e, ‖sumW P Y z e - 1‖ < 1/2
  argument : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t, ‖arg P Y z t‖ ≤ 4*‖Y‖
  fixed : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ e,
    sumW P Y z e * avg P (fun s => complexH s.2 (arg P Y z s.1)) e = 1

theorem closed_disc :
    ∃ M : ℝ, 0 < M ∧ ∀ {U : Type} [Fintype U] (R : Pairing U) [Fintype (Edge R)],
      (∀ e, M ≤ (degree R e : ℝ)) → DiscSolution R (input R) := by
  obtain ⟨D,δ,hD,hd,hlt,hψ,hH,hc⟩ := ψ_radius
  obtain ⟨C,hC,hb⟩ := coefficient hD hψ
  let a := min (Real.sqrt (δ/24)) (Real.sqrt (1/4/C))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨2*Real.pi/a,by positivity,?_⟩
  intro U inst R inst' hg
  have he (e) : ell R e ≤ a := by
    rw [ell,div_le_iff₀ (deg_pos R e),mul_comm a]
    exact (div_le_iff₀ ha).mp (hg e)
  have hy (e) : input R e ≤ δ/24 := by
    exact (pow_le_pow_left₀ (ell_pos R e).le ((he e).trans (min_le_left _ _)) 2).trans
      (Real.sq_sqrt (by positivity)).le
  have hu (e) : C * input R e ≤ 1/4 := by
    rw [mul_comm,← le_div_iff₀ hC]
    exact (pow_le_pow_left₀ (ell_pos R e).le ((he e).trans (min_le_right _ _)) 2).trans
      (Real.sq_sqrt (by positivity)).le
  have hn : ‖input R‖ ≤ δ/24 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ input R e from sq_nonneg _)]
    exact hy e
  have hs := tiny R hC hb hu (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [show argument R 1 = input R by ext; simp [argument,input]] at hs
  refine ⟨fun i x hx => agrees_of_hasSum hH i x (by linarith),
    fun i u hu => H_abs hD hd hlt hψ i (by linarith),
    fun _ hz => summable hs hz,fun _ hz => close_one hs hz,fun _ hz => arg_bound hs hz,?_⟩
  intro z hz e
  refine assemble hs hz ?_ e
  intro s
  obtain ⟨h1,h2,_⟩ := hs.rows_bound (fun _ => sq_nonneg _) hd (fun i => (hy i).trans (by linarith)) s.1
  exact (complex_sum s.2 (rows R ψ (input R) s.1) (hc s.2 _ h1 h2).2 hz (rows_sum hs hz s.1)).1

end CFMPA.Volume.Series.Disc

