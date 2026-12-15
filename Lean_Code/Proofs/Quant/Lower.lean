import Lean_Code.Proofs.Quant.ReserveLimit
import Lean_Code.Interfaces.SmallAngle

/-! R2 Theorem 1.3, both sharp length bounds. We use the five-mark
projection at each opposite edge to prove an upper angle estimate for
short lengths. No lower bound on neighbouring lengths is used. -/
namespace CFMPA.Quant
open CFMP7 CFMP7.Realization CFMP7.Spec Real
open scoped Classical

variable {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)

theorem cosh_ceiling (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    cosh (L e) ≤ 18.3 := by
  have hh : 7 * L e ≤ 25.1 := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast s e : (7:ℝ) ≤ degree P e) (g.1 e).le).trans (length_upper P h s g e)
  have he : L e ≤ 4 * log 2.455 := by
    have hu : 25.1 / 28 ≤ log 2.455 := by
      refine le_trans ?_ (Annulus.log_bounds 2.455 (by norm_num) 5).1
      norm_num [Annulus.oddSum]
    linarith only [hh,hu]
  refine (cosh_strictMonoOn.monotoneOn (g.1 e).le ((g.1 e).le.trans he) he).trans ?_
  rw [cosh_eq,exp_neg,show (4:ℝ) * log 2.455 = (4:ℕ)*log 2.455 by norm_num,
    exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2.455)]
  norm_num

theorem short_angle (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (v : SlotAt T) (hu : L (read P v) ≤ 0.43) :
    dihedral P (cosh ∘ L) v ≤ 2.10 * L (read P v) := by
  let x := localSix P (cosh ∘ L) v
  have hf : x 5 ≤ 18.3 := cosh_ceiling P h s g _
  have hm := geometry_average P h s g v
  obtain ⟨hl,cl,_⟩ := g
  have hx (i) : 1 ≤ x i := (cl.pos _).le
  have h0 : x 0 = cosh (L (read P v)) := by
    unfold x localSix
    rw [Hessian.base_zero]
    rfl
  have hangle : Gram.angle (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∈ Set.Ioo 0 π := cl.angles v
  rw [h0] at hangle
  have hΔ := Hessian.delta_of_angle (Gram.cosh_gt_one (hl _)) (hx 1) (hx 2)
    (hx 3) (hx 4) hangle
  change Gram.angle (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ _
  rw [h0]
  exact Review.angle_small (hl _).le hu (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) hf hm hΔ.le

theorem length_lower (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    2*π/2.10 ≤ degree P e * L e := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2.10)]
  by_cases hu : L e ≤ 0.43
  · have hr (v) (hv : v ∈ slots P e) : dihedral P (cosh ∘ L) v ≤ 2.10*L e := by
      have hh := short_angle P h s g v
      rw [(Finset.mem_filter.mp hv).2] at hh
      exact hh hu
    have ht := Finset.sum_le_sum hr
    rw [Finset.sum_const,nsmul_eq_mul,(geometry_equations P g).2 e] at ht
    unfold degree
    linarith only [ht]
  have hs : (7:ℝ) ≤ degree P e := by exact_mod_cast s e
  linarith only [mul_le_mul hs (le_of_not_ge hu) (by norm_num) (by linarith),pi_lt_d6]

theorem length_sharp (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    π^2/(2*(1+Astar)) ≤ degree P e * L e ∧ degree P e * L e ≤ 1687904/66975 := by
  refine ⟨le_trans ?_ (length_lower P h s g e),(length_upper P h s g e).trans (by norm_num)⟩
  rw [div_le_div_iff₀ (by norm_num [Astar]) (by norm_num)]
  unfold Astar
  linarith only [mul_le_mul_of_nonneg_left pi_lt_d6.le pi_pos.le,pi_pos]

theorem length_bounds (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    2.98 < degree P e * L e ∧ degree P e * L e < 25.21 := by
  constructor
  · exact lt_of_lt_of_le (by rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2.10)]; linarith only [pi_gt_d6]) (length_lower P h s g e)
  exact (length_upper P h s g e).trans_lt (by norm_num)

theorem quant (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    (∀ v, dihedral P (cosh ∘ L) v < 21331/6800) ∧
    ∀ e, 2.98 < degree P e * L e ∧ degree P e * L e < 25.21 :=
  ⟨dihedral_lt P h s g,length_bounds P h s g⟩

end CFMPA.Quant
