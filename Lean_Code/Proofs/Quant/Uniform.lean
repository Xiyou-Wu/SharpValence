import Lean_Code.Proofs.Quant.Dihedral

/-! A scale-free preliminary estimate valid for all valences ≥7.
This suffices to enter the small-length regime uniformly as m grows. -/
namespace CFMPA.Quant
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Assembly Real
open scoped Classical

theorem face_ceiling {a b d R : ℝ} (ha : a ∈ Set.Icc (1:ℝ) R)
    (hb : b ∈ Set.Icc (1:ℝ) R) (hd : d ∈ Set.Icc (1:ℝ) R) :
    Gram.face a b d ≤ Gram.face R R R := by
  have ha0 := zero_le_one.trans ha.1
  have hb0 := zero_le_one.trans hb.1
  have hd0 := zero_le_one.trans hd.1
  have hr0 := ha0.trans ha.2
  unfold Gram.face
  gcongr <;> first | exact ha.2 | exact hb.2 | exact hd.2

theorem angle_scale {x b c d e f R D F : ℝ}
    (hx : 0 ≤ x) (ha : cosh x ∈ Set.Icc (1:ℝ) R)
    (hb : b ∈ Set.Icc (1:ℝ) R) (hc : c ∈ Set.Icc (1:ℝ) R)
    (hd : d ∈ Set.Icc (1:ℝ) R) (he : e ∈ Set.Icc (1:ℝ) R)
    (hD : 0 ≤ D) (hΔ : D^2 ≤ Gram.delta (cosh x) b c d e f)
    (hF : Gram.face R R R ≤ F) :
    x*D ≤ Gram.angle (cosh x) b c d e f * F := by
  have h0 := Gram.face_pos ha.1 hb.1 hd.1
  have h1 := Gram.face_pos ha.1 hc.1 he.1
  have h2 := (face_ceiling ha hb hd).trans hF
  have h3 := (face_ceiling ha hc he).trans hF
  have h4 := Real.sqrt_pos.mpr (mul_pos h0 h1)
  have h5 : √(Gram.face (cosh x) b d * Gram.face (cosh x) c e) ≤ F :=
    (Real.sqrt_le_iff).mpr ⟨h0.le.trans h2,by rw [sq]; exact mul_le_mul h2 h3 h1.le (h0.le.trans h2)⟩
  have hs := Gram.sin_angle ha.1 hb.1 hc.1 hd.1 he.1 ((sq_nonneg D).trans hΔ)
  rw [← Real.sinh_sq,Real.sqrt_sq (sinh_nonneg_iff.mpr hx)] at hs
  have hn := Gram.angle_nonneg (cosh x) b c d e f
  apply le_trans (mul_le_mul (self_le_sinh_iff.mpr hx) (Real.le_sqrt_of_sq_le hΔ)
    hD (sinh_nonneg_iff.mpr hx))
  rw [← (eq_div_iff h4.ne').mp hs]
  exact mul_le_mul (Real.sin_le hn) h5 h4.le hn

variable {T : Type} [Fintype T] (P : Pairing T)

theorem determinant_gap {L : Spec.Edge P → ℝ} (g : Geometry P L)
    (cap : ∀ v, dihedral P (cosh ∘ L) v ≤ π - 1/200)
    (t : T) : 1/3000 < Limits.Δ L (baseSlot P t) := by
  obtain ⟨_,cl,_⟩ := g
  let z (i : Fin 6) := Limits.X L (baseSlot P t i)
  have hz (i) : 1 < z i := cl.pos _
  have hp := Hessian.delta_of_angle (f := z 5) (hz 0) (hz 1).le (hz 2).le (hz 3).le
    (hz 4).le (cl.angles (t,0))
  apply Gram.delta_lower (hz 0).le (hz 1).le (hz 2).le (hz 3).le (hz 4).le (hz 5).le hp.le
  · exact cap (t,5)
  · rw [← Gram.angle_swap_opp]
    exact cap (t,4)
  · exact cap (t,3)

theorem angle_lower_coarse {L : Spec.Edge P → ℝ} (g : Geometry P L)
    (cap : ∀ v, dihedral P (cosh ∘ L) v ≤ π - 1/200)
    (hl : ∀ e, L e ≤ 4) (v : SlotAt T) :
    L (read P v) ≤ 3850000 * dihedral P (cosh ∘ L) v := by
  let a := baseSlot P v.1 ∘ rotate v.2
  have he : a 0 = read P v := by
    unfold a rotate
    rw [Function.comp_apply,Hessian.base_zero]
    rfl
  have hd : (1/55:ℝ)^2 ≤ Limits.Δ L a := by
    unfold a
    rw [rotated_delta]
    exact le_trans (by norm_num) (determinant_gap P g cap v.1).le
  have hn (i) : Limits.X L (a i) ∈ Set.Icc (1:ℝ) 32 :=
    ⟨Gram.cosh_ge_one _,(Gram.cosh_upper (g.1 _).le (hl _)).le⟩
  have hs := angle_scale (g.1 (a 0)).le (hn 0) (hn 1) (hn 2) (hn 3) (hn 4)
    (by norm_num : (0:ℝ) ≤ 1/55) (f := Limits.X L (a 5)) hd
    (by norm_num [Gram.face] : Gram.face 32 32 32 ≤ 70000)
  change L (a 0)*(1/55) ≤ dihedral P (cosh ∘ L) v * 70000 at hs
  rw [he] at hs
  linarith only [hs]

variable [Nonempty T]

theorem uniform_scale (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    (degree P e : ℝ)*L e < 25000000 := by
  obtain ⟨hl,cap⟩ := geometry_cap P h s g
  have hsum : (∑ _ ∈ slots P e, L e) ≤
      ∑ v ∈ slots P e, 3850000 * dihedral P (cosh ∘ L) v := by
    apply Finset.sum_le_sum
    intro v hv
    have hu := angle_lower_coarse P g cap hl v
    rw [(Finset.mem_filter.mp hv).2] at hu
    exact hu
  rw [← Finset.mul_sum,(geometry_equations P g).2 e,Finset.sum_const,nsmul_eq_mul] at hsum
  unfold degree
  linarith only [hsum,pi_lt_d20]

theorem uniform_small (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L)
    {m : ℕ} (hm : ∀ e, m ≤ degree P e) (hm0 : 0 < m) (e : Spec.Edge P) :
    L e < 25000000 / (m : ℝ) := by
  rw [lt_div_iff₀ (by exact_mod_cast hm0),mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hm e) (g.1 e).le)
    (uniform_scale P h s g e)

end CFMPA.Quant
