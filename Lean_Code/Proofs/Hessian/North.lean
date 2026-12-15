import Lean_Code.Proofs.KleinMap
import Lean_Code.Proofs.Descent.Fubini
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A projective parametrization of one quadrant of the ideal octahedron.
The two horizontal coordinates are positive. The final coordinate s is the
affine distance below the north pole. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density Set MeasureTheory Real

def quadrant : Set Param := {y | 0 < y 1 ∧ 0 < y 0 ∧ y ∈ oct}

private def positiveSlice (i : Fin 3) : Set Param := {p | 0 < p i}
private theorem slice_meas (i) : MeasurableSet (positiveSlice i) :=
  (isOpen_lt continuous_const (continuous_apply i)).measurableSet

private theorem half_integral (i : Fin 3) (f : Param → ℝ) (hf : Integrable f)
    (he : ∀ y t, f (Flux.line i y |t|) = f (Flux.line i y t)) :
    (∫ p, f p) = 2 * ∫ p, (positiveSlice i).indicator f p := by
  rw [Flux.by_lines i hf,Flux.by_lines i (hf.indicator (slice_meas i)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hh := integral_comp_abs (f := fun t => f (Flux.line i y t))
  simp only [he] at hh
  rw [hh,← integral_indicator measurableSet_Ioi]
  simp [positiveSlice,Set.indicator]

theorem quadrant_meas : MeasurableSet quadrant :=
  (slice_meas 1).inter ((slice_meas 0).inter
    (isClosed_le (by fun_prop) continuous_const).measurableSet)

theorem v8_quadrant : v8 = 4 * ∫ y in quadrant, rho y := by
  have hm : MeasurableSet oct := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h := rho_integrable.integrable_indicator hm
  have ha := half_integral 0 (oct.indicator rho) h (by
    intro y t
    change (if |(|t|)| + |y 0| + |y 1| ≤ 1 then 1/(1-(|t|^2+y 0^2+y 1^2))^2 else 0) =
      (if |t| + |y 0| + |y 1| ≤ 1 then 1/(1-(t^2+y 0^2+y 1^2))^2 else 0)
    simp)
  have hb := half_integral 1 ((positiveSlice 0).indicator (oct.indicator rho))
    (h.indicator (slice_meas 0)) (by
    intro y t
    change (if 0 < y 0 then (if |y 0|+|(|t|)|+|y 1| ≤ 1 then
      1/(1-(y 0^2+|t|^2+y 1^2))^2 else 0) else 0) =
      (if 0 < y 0 then (if |y 0|+|t|+|y 1| ≤ 1 then
      1/(1-(y 0^2+t^2+y 1^2))^2 else 0) else 0)
    simp)
  rw [v8_eq,← integral_indicator hm,ha,hb,← mul_assoc,← integral_indicator quadrant_meas]
  rw [Set.indicator_indicator,Set.indicator_indicator]
  norm_num
  rw [Set.inter_assoc]
  rfl

def roof (u : ℝ) := 2/(1+u)
def northSet : Set Param := {p | p 0 ∈ Ioc (0:ℝ) 1 ∧ p 1 ∈ Ioo (-1:ℝ) 1 ∧
  p 2 ∈ Ioc (0:ℝ) (roof (p 0))}

def north (p : Param) : Param :=
  ![p 2 * p 0 * (1+p 1)/2, p 2 * p 0 * (1-p 1)/2, 1-p 2]
def south (y : Param) : Param :=
  ![(y 0+y 1)/(1-y 2),(y 0-y 1)/(y 0+y 1),1-y 2]

theorem north_meas : MeasurableSet northSet := by
  simp only [northSet,mem_Ioc,mem_Ioo,setOf_and]
  unfold roof
  measurability

private theorem north_val {p} (hp : p ∈ northSet) : north p ∈ quadrant := by
  rcases hp with ⟨⟨hu,hU⟩,⟨ht,hT⟩,hs,hS⟩
  have h1 : 0 < 1+p 1 := by linarith
  have h2 : 0 < 1-p 1 := by linarith
  have hx : 0 < north p 0 := by change 0 < p 2*p 0*(1+p 1)/2; positivity
  have hy : 0 < north p 1 := by change 0 < p 2*p 0*(1-p 1)/2; positivity
  refine ⟨hy,hx,?_⟩
  change |north p 0| + |north p 1| + |north p 2| ≤ _
  rw [abs_of_pos hx,abs_of_pos hy,← le_sub_iff_add_le',abs_le]
  have hc := (le_div_iff₀ (by positivity : 0 < 1+p 0)).mp hS
  simp [north]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hU hs.le]

private theorem south_north {p} (hp : p ∈ northSet) : south (north p) = p := by
  have hu := hp.1.1
  have hs := hp.2.2.1
  have he : north p 0 + north p 1 = p 2 * p 0 := by simp [north]; ring
  have h0 : north p 2 = 1-p 2 := rfl
  ext i
  fin_cases i
  · change (north p 0 + north p 1)/(1-north p 2) = p 0
    rw [he,h0,sub_sub_cancel,mul_div_cancel_left₀ _ hs.ne']
  · change (north p 0 - north p 1)/(north p 0 + north p 1) = p 1
    rw [he,div_eq_iff (mul_pos hs hu).ne']
    simp [north]; ring
  · change 1-north p 2 = p 2
    rw [h0]; ring

theorem north_inj : InjOn north northSet :=
  fun _ ha _ hb he => (south_north ha).symm.trans ((congrArg south he).trans (south_north hb))

theorem north_image : north '' northSet = quadrant := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h => north_val h) ?_
  rintro y ⟨hy,hx,h⟩
  change |y 0|+|y 1|+|y 2| ≤ 1 at h
  rw [abs_of_pos hx,abs_of_pos hy] at h
  have hs : 0 < 1-y 2 := by linarith [le_abs_self (y 2)]
  have ha := add_pos hx hy
  refine ⟨south y,?_,?_⟩
  · change (y 0+y 1)/(1-y 2) ∈ Ioc (0:ℝ) 1 ∧ (y 0-y 1)/(y 0+y 1) ∈ Ioo (-1:ℝ) 1 ∧
      1-y 2 ∈ Ioc (0:ℝ) (roof ((y 0+y 1)/(1-y 2)))
    have hu := div_pos ha hs
    refine ⟨⟨hu,(div_le_iff₀ hs).mpr (by linarith [le_abs_self (y 2)])⟩,
      ⟨(lt_div_iff₀ ha).mpr (by linarith),(div_lt_iff₀ ha).mpr (by linarith)⟩,hs,?_⟩
    rw [roof,le_div_iff₀ (by positivity),mul_add,mul_div_cancel₀ _ hs.ne']
    linarith [neg_le_abs (y 2)]
  · ext i
    fin_cases i <;> simp [north,south] <;> field_simp <;> ring

end CFMPA.Oct
