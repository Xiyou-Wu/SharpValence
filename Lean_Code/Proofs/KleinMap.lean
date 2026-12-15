import Lean_Code.Proofs.Klein

noncomputable section
namespace CFMPA.Oct
open CFMPA.Density CFMP7 CFMP7.Realization Set MeasureTheory

def mat : Matrix (Fin 3) (Fin 3) ℝ := !![0,-2,-2; -2,0,-2; -2,-2,0]
def lin : Param →L[ℝ] Param := mat.toLin'.toContinuousLinearMap
def klein (p : Param) := (fun _ => (1:ℝ)) + lin p
def inv (y : Param) : Param :=
  ![(1+y 0-y 1-y 2)/4,(1-y 0+y 1-y 2)/4,(1-y 0-y 1+y 2)/4]

theorem klein_eq (p : Param) :
    klein p = ![1-2*p 1-2*p 2,1-2*p 0-2*p 2,1-2*p 0-2*p 1] := by
  change (fun _ => (1:ℝ)) + mat.toLin' p = _
  ext i
  fin_cases i <;> simp [Matrix.toLin'_apply,dotProduct,
    mat,Fin.sum_univ_succ] <;> ring

theorem lin_det : lin.det = -16 := by
  change LinearMap.det mat.toLin' = _
  rw [LinearMap.det_toLin']
  rw [Matrix.det_fin_three]
  simp [mat]
  norm_num

theorem der (p : Param) (_ : p ∈ domain 1) :
    HasFDerivWithinAt klein lin (domain 1) p :=
  (lin.hasFDerivAt.const_add (fun _ => (1:ℝ))).hasFDerivWithinAt

theorem left_inv (p : Param) : inv (klein p) = p := by
  ext i; fin_cases i <;> simp [inv,klein_eq] <;> ring

theorem right_inv (y : Param) : klein (inv y) = y := by
  ext i; fin_cases i <;> simp [inv,klein_eq] <;> ring

theorem inj : InjOn klein (domain 1) := (Function.LeftInverse.injective left_inv).injOn

theorem mem_oct (y : Param) : inv y ∈ domain 1 ↔ y ∈ oct := by
  simp [domain,Fin.forall_fin_succ,point,inv,oct]
  constructor
  · intro h
    rcases h with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,i⟩⟩
    rcases le_total 0 (y 0) with h0|h0 <;> rcases le_total 0 (y 1) with h1|h1 <;>
      rcases le_total 0 (y 2) with h2|h2 <;>
      simp only [abs_of_nonneg,abs_of_nonpos, *] <;> linarith
  intro h
  have ha := le_abs_self (y 0)
  have hb := le_abs_self (y 1)
  have hc := le_abs_self (y 2)
  have hd := neg_le_abs (y 0)
  have he := neg_le_abs (y 1)
  have hf := neg_le_abs (y 2)
  repeat' constructor
  all_goals linarith

theorem image_eq : klein '' domain 1 = oct := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [← mem_oct,left_inv]
  intro hy
  exact ⟨inv y,(mem_oct y).mpr hy,right_inv y⟩

theorem domain_meas : MeasurableSet (domain 1) := by
  apply IsClosed.measurableSet
  simp only [domain,setOf_forall,setOf_and]
  apply isClosed_iInter
  intro i
  have h := (continuous_apply i).comp point_cont
  exact (isClosed_le continuous_const h).inter
    (isClosed_le (continuous_const.mul h) continuous_const)

theorem normQ_klein (p : Param) :
    normQ 1 p = (1-((klein p 0)^2+(klein p 1)^2+(klein p 2)^2))/2 := by
  simp [normQ,point,Fin.sum_univ_succ,klein_eq]; ring

theorem transport :
    (fun p => |lin.det| • rho (klein p)) = (fun p => jac 1 / normQ 1 p ^ 2) := by
  ext p
  simp only [jac_one,normQ_klein,lin_det,smul_eq_mul,rho]
  rw [div_pow,div_div_eq_mul_div]
  norm_num
  ring

theorem rho_integrable : IntegrableOn rho oct := by
  rw [← image_eq,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    MeasureTheory.volume (f' := fun _ => lin) domain_meas der inj,transport,
    ← integrable_indicator_iff domain_meas]
  refine majorant_integrable.mono' ?_ (off_corners.mono fun _ =>
    integrand_bound le_rfl (by norm_num) (by rw [jac_one]; norm_num))
  have hc (i) := (continuous_apply i).comp point_cont
  have hq : Continuous (normQ 1) := continuous_finset_sum _ fun i _ =>
    (hc i).mul (continuous_const.sub (continuous_const.mul (hc i)))
  exact (measurable_const.div (hq.measurable.pow_const 2)).aestronglyMeasurable.indicator domain_meas

theorem v8_eq : v8 = ∫ y in oct, rho y := by
  rw [← image_eq,integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume (f' := fun _ => lin) domain_meas der inj,transport,
    v8,integrand,integral_indicator domain_meas]
end CFMPA.Oct
