import Lean_Code.Proofs.Hessian.Uniform
import Lean_Code.Proofs.Quant.Dihedral

/-! R2 Proposition disagreement. Use two supporting planes and the mean
value theorem on a uniform initial part of each chord. This also covers
chords leaving the ordinary locus. -/
noncomputable section
namespace CFMPA.Volume
open Real Set CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Local CFMPA.Global CFMPA.Hessian

private theorem chord_pos {x y : Six} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (i : I) : 0 < (x + t • (y-x)) i := by
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  linarith only [mul_nonneg (sub_nonneg.mpr ht') (hx i).le,mul_pos ht (hy i)]

private theorem chord {x y : Six} {δ c C : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : ∀ z : Six, (∀ i, 0 < z i) → ‖z-x‖ ≤ δ → z ∈ domain ∧
      ∀ v, c * sq v ≤ J z v v ∧ J z v v ≤ C * sq v)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hd : t * ‖y-x‖ ≤ δ) :
    let d := y-x
    let a := angleForm (x+t • d) d - angleForm x d
    c * sq d * t ≤ a ∧ a ≤ C * sq d * t := by
  let d := y-x
  let f (z : ℝ) := evalAngle (x + z • d) d
  let g (z : ℝ) := J (x + z • d) d d
  have hh (z : ℝ) (hz : z ∈ Ioo (0:ℝ) t) :
      x + z • d ∈ domain ∧ ∀ v, c * sq v ≤ J (x + z • d) v v ∧
        J (x + z • d) v v ≤ C * sq v := by
    refine hu _ (chord_pos hx hy hz.1 (hz.2.le.trans ht')) ?_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz.1]
    exact (mul_le_mul_of_nonneg_right hz.2.le (norm_nonneg _)).trans hd
  have hc : ContinuousOn f (Icc 0 t) :=
    ((eval_cont d).comp (show Continuous (fun z : ℝ => x + z • d) by fun_prop)).continuousOn
  have hg (z : ℝ) (hz : z ∈ Ioo (0:ℝ) t) : HasDerivAt f (g z) z :=
    J_line_deriv x d d (hh z hz).1
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f g ht hc hg
  have h1 := (hh z hz).2 d
  change c * sq d ≤ g z ∧ g z ≤ C * sq d at h1
  rw [h] at h1
  simp only [f,zero_smul,add_zero,sub_zero] at h1
  dsimp only
  rw [angleForm_apply,angleForm_apply]
  exact ⟨(le_div_iff₀ ht).mp h1.1,(div_le_iff₀ ht).mp h1.2⟩

private theorem far_chord (x y : Six) :
    angleForm y (y-x) - angleForm x (y-x) ≤ 6*π*‖y-x‖ := by
  rw [angleForm_apply,angleForm_apply,← Finset.sum_sub_distrib]
  have h (i : I) : (y-x) i * angle y i - (y-x) i * angle x i ≤ π*‖y-x‖ := by
    have hu (z : Six) : angle z i ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
    have he : |angle y i - angle x i| ≤ π := by
      rw [abs_le]
      constructor <;> linarith [(hu x).1,(hu y).1,(hu x).2,(hu y).2]
    rw [← mul_sub,mul_comm]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul he (norm_le_pi_norm (y-x) i) (abs_nonneg _) pi_pos.le
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp [mul_assoc])

private theorem objective (v : ℝ) (x y : Six) :
    obj (cov (2*v)) (angle x) y - obj (cov (2*v)) (angle x) x =
      (cov (2*v) y - cov (2*v) x - angleForm x (y-x))/2 := by
  simp only [obj,angleForm_apply,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

theorem uniform_quadratic : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ β : Six, Pos7 β → (∀ i, invLength β i ≤ 10) ∧
      ∀ y : Six, (∀ i, 0 < y i) → (∀ i, y i ≤ 10) → ∀ v : ℝ,
      let x := invLength β
      let F := obj (cov (2*v)) β y - obj (cov (2*v)) β x
      c * sq (y-x) ≤ F ∧ F ≤ C * sq (y-x) := by
  obtain ⟨δ,c,C,hδ,hc,hC,h⟩ := uniform_hessian
  let t := min (1/2 : ℝ) (δ/20)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let B := max C (6*π/δ)
  have hB := hC.trans_le (le_max_left C (6*π/δ))
  refine ⟨(1-t)*c*t/2,B/2, by have := sub_pos.mpr ht'; positivity,half_pos hB,?_⟩
  intro β hp
  obtain ⟨hz,hu⟩ := h β hp
  refine ⟨hz,?_⟩
  intro y hy hb v
  let x := invLength β
  let d := y-x
  let z := x + t • d
  have hx : ∀ i, 0 < x i := invLength_pos (cube_of_pos7 hp)
  have ha : angle x = β := invLength_right (cube_of_pos7 hp)
  have hs : 0 ≤ sq d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx' : x ∈ orthant := fun i => (hx i).le
  have hy' : y ∈ orthant := fun i => (hy i).le
  have hz' : z ∈ orthant := fun i => (chord_pos hx hy ht ht'.le i).le
  have eq : obj (cov (2*v)) β y - obj (cov (2*v)) β x =
      (cov (2*v) y - cov (2*v) x - angleForm x d)/2 := by
    simpa only [ha] using objective v x y
  change _ ≤ obj _ _ _ - obj _ _ _ ∧ obj _ _ _ - obj _ _ _ ≤ _
  rw [eq]
  constructor
  · have hn : ‖d‖ ≤ 20 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
      change ‖y i - x i‖ ≤ _
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hx i,hy i,hb i,show x i ≤ 10 from hz i]
    have hδ' : t * ‖d‖ ≤ δ :=
      (mul_le_mul_of_nonneg_left hn ht.le).trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 20)).mp
        (min_le_right _ _))
    have h₁ := (chord hx hy hu ht ht'.le hδ').1
    have h₂ := cov_support (2*v) hx' hz'
    have h₃ := cov_support (2*v) hz' hy'
    rw [show z-x = t • d by unfold z; abel,map_smul,smul_eq_mul] at h₂
    rw [show y-z = (1-t) • d by unfold z d; rw [sub_smul,one_smul]; abel,
      map_smul,smul_eq_mul] at h₃
    change c*sq d*t ≤ angleForm z d - angleForm x d at h₁
    change (1-t)*c*t/2 * sq d ≤ _
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'.le),h₂,h₃]
  · have hg : angleForm y d - angleForm x d ≤ B * sq d := by
      by_cases hd : ‖d‖ ≤ δ
      · have hh := (chord hx hy hu zero_lt_one le_rfl (by simpa using hd)).2
        simp only [one_smul,add_sub_cancel,mul_one] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
      apply (far_chord x y).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right C (6*π/δ)) hs)
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (le_of_not_ge hd) (norm_nonneg d)).trans
          (by rw [← _root_.sq]; exact norm_sq_le d)) (by positivity)
    have h₁ := cov_support (2*v) hy' hx'
    rw [show x-y = -d by unfold d; abel,map_neg] at h₁
    change _ ≤ B/2 * sq d
    linarith only [hg,h₁]

theorem disagreement_uniform : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)],
    Review.NoReturn P → Seven P → ∀ L, Geometry P L → ∀ v,
    c*S P ≤ loss P v L ∧ loss P v L ≤ C*S P := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform_quadratic
  refine ⟨c,C,hc,hC,?_⟩
  intro T inst P inst' hn hs L hL v
  have hh (t : T) := h (beta P t) (beta_pos7 P hs t)
  have he := geometry_equations P hL
  apply disagreement P v hs he hc.le
  · intro t
    letI : Nonempty T := ⟨t⟩
    have hu := (Quant.geometry_cap P hn hs hL).1
    exact ((hh t).2 (pull P L t) (fun i => he.1 _) (fun i =>
      (hu _).trans (by norm_num)) v).1
  · intro t
    have hu := avgLen_upper P (fun a => (hh a).1)
    exact ((hh t).2 (pull P (avgLen P) t) (fun i => avgLen_pos P hs _) (fun i => hu _) v).2

end CFMPA.Volume
