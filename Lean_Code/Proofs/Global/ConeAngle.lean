import Lean_Code.Proofs.Sharp.Model
import Lean_Code.Proofs.Volume.TangentRay

/-! R2 Lemma 7.2. Metric similarity of two tangent charts preserves the
angle of each sector, with a possible reversal of the ordered rays. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set

theorem det_angle {u v : XY} (hu : u ≠ 0) (hv : v ≠ 0) :
    det u v = ‖asComplex u‖ * ‖asComplex v‖ * Angle.sin (direction v - direction u) := by
  have h := norm_ne_zero_iff.mpr (asComplex_ne hu)
  have k := norm_ne_zero_iff.mpr (asComplex_ne hv)
  rw [direction,direction,← Angle.coe_sub,Angle.sin_coe,Real.sin_sub,Complex.sin_arg,
    Complex.sin_arg,Complex.cos_arg (asComplex_ne hu),Complex.cos_arg (asComplex_ne hv)]
  unfold det
  field_simp
  simp only [asComplex]
  ring

theorem dot_angle {u v : XY} (hu : u ≠ 0) (hv : v ≠ 0) :
    u.1*v.1+u.2*v.2 = ‖asComplex u‖ * ‖asComplex v‖ * Angle.cos (direction v - direction u) := by
  have h := norm_ne_zero_iff.mpr (asComplex_ne hu)
  have k := norm_ne_zero_iff.mpr (asComplex_ne hv)
  rw [direction,direction,← Angle.coe_sub,Angle.cos_coe,Real.cos_sub,Complex.sin_arg,
    Complex.sin_arg,Complex.cos_arg (asComplex_ne hu),Complex.cos_arg (asComplex_ne hv)]
  field_simp
  simp only [asComplex]
  ring

theorem angle_linear {u v : XY} (hu : u ≠ 0) (hv : v ≠ 0) (A : XY →ₗ[ℝ] XY)
    {k : ℝ} (hk : 0 < k) (hm : ∀ x, (A x).1^2+(A x).2^2=k*(x.1^2+x.2^2)) :
    A u ≠ 0 ∧ A v ≠ 0 ∧
    (direction (A v)-direction (A u) = direction v-direction u ∨
     direction (A u)-direction (A v) = direction v-direction u) := by
  have hn (x : XY) : ‖asComplex (A x)‖ = √k * ‖asComplex x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hk.le,Complex.sq_norm,Complex.sq_norm,
      Complex.normSq_apply,Complex.normSq_apply]
    simpa [asComplex,pow_two] using hm x
  have he (x : XY) (hx : x ≠ 0) : A x ≠ 0 := by
    have H := hn x
    have hp := mul_pos (Real.sqrt_pos.mpr hk) (norm_pos_iff.mpr (asComplex_ne hx))
    intro h
    rw [← H,h,show asComplex 0 = 0 from rfl,norm_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨he _ hu,he _ hv,?_⟩
  have hd : (A u).1*(A v).1+(A u).2*(A v).2 = k*(u.1*v.1+u.2*v.2) := by
    have h := hm (u+v)
    rw [map_add,Prod.fst_add,Prod.snd_add,Prod.fst_add,Prod.snd_add] at h
    linear_combination (h - hm u - hm v)/2
  rw [dot_angle (he _ hu) (he _ hv),dot_angle hu hv,hn,hn,
    mul_mul_mul_comm,← pow_two,Real.sq_sqrt hk.le,← mul_assoc k (‖asComplex u‖ * ‖asComplex v‖)] at hd
  have hh := mul_left_cancel₀ (mul_ne_zero hk.ne' (mul_ne_zero
    (norm_ne_zero_iff.mpr (asComplex_ne hu)) (norm_ne_zero_iff.mpr (asComplex_ne hv)))) hd
  rcases Angle.cos_eq_iff_eq_or_eq_neg.mp hh with h|h
  · exact .inl h
  · exact .inr (by rw [← neg_sub,h,neg_neg])

theorem det_pos_of_angle {u v : XY} {α : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : α ∈ Ioo (0:ℝ) π) (h : (α : Angle) = direction v - direction u) :
    0 < det u v := by
  rw [det_angle hu hv,← h,Angle.sin_coe]
  exact mul_pos (mul_pos (norm_pos_iff.mpr (asComplex_ne hu))
    (norm_pos_iff.mpr (asComplex_ne hv))) (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2)

theorem cone_coords {u v : XY} (h : 0 < det u v) (x : XY) :
    x = (det x v / det u v) • u + (det u x / det u v) • v := by
  unfold det at h ⊢
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff h.ne'] <;> ring

end CFMPA.Dir
