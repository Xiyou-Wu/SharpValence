import Lean_Code.Proofs.Global.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Regular truncated blocks in the simplex chart, including the ideal
octahedral limit. At the six ideal corners the density is singular of
order two in three dimensions. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density CFMP7 CFMP7.Realization CFMP7.Cell
open Filter MeasureTheory Real Set Finset
open scoped Topology

def domain (a : ℝ) : Set Param :=
  {p | ∀ i, 0 ≤ point p i ∧ (a+1)*point p i ≤ a}

def normQ (a : ℝ) (p : Param) :=
  ∑ i, point p i * (a - (a+1)*point p i)

def jac (a : ℝ) := √(Gram.delta a a a a a a)
def integrand (a : ℝ) := (domain a).indicator (fun p => jac a / normQ a p ^ 2)
def v8 := ∫ p, integrand 1 p
abbrev Bits := Fin 3 → Bool
def cornerAt (b : Bits) : Param := fun i => if b i then 1/2 else 0

variable {a : ℝ} {p : Param}

theorem point_succ (p : Param) (i : Fin 3) : point p i.succ = p i := by
  fin_cases i <;> rfl

theorem normQ_nonneg (h : p ∈ domain a) : 0 ≤ normQ a p :=
  sum_nonneg fun i _ => mul_nonneg (h i).1 (sub_nonneg.mpr (h i).2)

private theorem component (ha : 1 ≤ a) (hu : a ≤ 2) (h : p ∈ domain a) (i : Idx) :
    |point p i - (if 1/4 ≤ point p i then 1/2 else 0)| ≤ 3 * normQ a p := by
  let x := point p
  have hn := normQ_nonneg h
  have hi : x i * (a - (a+1)*x i) ≤ normQ a p :=
    single_le_sum (f := fun j => x j * (a - (a+1)*x j))
      (fun j _ => mul_nonneg (h j).1 (sub_nonneg.mpr (h j).2)) (mem_univ i)
  have he : x i ≤ 2/3 := by
    have hc : (a+1)*x i ≤ a := (h i).2
    apply le_of_mul_le_mul_left _ (show 0 < a+1 by linarith)
    linarith
  have hx : 0 ≤ x i := (h i).1
  change |x i - (if 1/4 ≤ x i then 1/2 else 0)| ≤ _
  split
  next hq =>
    rw [abs_le]
    constructor
    · have h1 : 2*(1/2-x i) ≤ a - (a+1)*x i := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (show x i ≤ 1 by linarith))]
      have h2 : 0 ≤ a - (a+1)*x i := sub_nonneg.mpr (h i).2
      nlinarith only [hi,hn,h1,mul_le_mul_of_nonneg_right hq h2]
    · by_cases ht : x i ≤ 1/2
      · linarith
      let S := univ.erase i
      have total : ∑ j ∈ S, x j = 1 - x i := by
        rw [show S = univ.erase i from rfl,sum_erase_eq_sub (mem_univ i),point_total]
      have h3 : ∑ j ∈ S, x j * (x i - 1/2) ≤ normQ a p := by
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (f := fun j => x j * (a - (a+1)*x j))
          (fun j _ _ => mul_nonneg (h j).1 (sub_nonneg.mpr (h j).2)))
        apply sum_le_sum
        intro j hj
        have hj' : x j ≤ 1-x i := (single_le_sum (f := x) (fun k _ => (h k).1) hj).trans_eq total
        apply mul_le_mul_of_nonneg_left _ (h j).1
        nlinarith only [ht,hj',mul_nonneg (sub_nonneg.mpr ha)
          (sub_nonneg.mpr (show x j ≤ 1 by linarith))]
      rw [← sum_mul,total] at h3
      nlinarith only [h3,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (le_of_not_ge ht))]
  next hq =>
    rw [sub_zero,abs_of_nonneg hx]
    have h1 : 1/2 ≤ a - (a+1)*x i := by
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hq)
        (show 0 ≤ a+1 by linarith),ha]
    nlinarith only [hi,hn,mul_le_mul_of_nonneg_left h1 hx]

theorem near_corner (ha : 1 ≤ a) (hu : a ≤ 2) (h : p ∈ domain a) :
    ∃ b, ‖p - cornerAt b‖ ≤ 3 * normQ a p ∧ ‖p - cornerAt b‖ ≤ 2 := by
  let b : Bits := fun i => decide (1/4 ≤ p i)
  refine ⟨b, (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (normQ_nonneg h))).mpr ?_,
    (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr ?_⟩
  · intro i
    simpa [Real.norm_eq_abs,cornerAt,b,point_succ] using component ha hu h i.succ
  · intro i
    have hi := h i.succ
    rw [point_succ] at hi
    have he : p i ≤ 1 := by nlinarith [hi.1,hi.2]
    simp only [Pi.sub_apply,Real.norm_eq_abs,cornerAt]
    split <;> rw [abs_le] <;> constructor <;> linarith [hi.1]

def kernel (r : ℝ) : ℝ := if r ≤ 2 then 100 / r^2 else 0
def majorant (p : Param) := ∑ b : Bits, kernel ‖p - cornerAt b‖

theorem kernel_integrable : Integrable (fun p : Param => kernel ‖p‖) := by
  apply (integrable_fun_norm_addHaar _ (f := kernel)).mpr
  have h : Integrable ((Set.Icc (0:ℝ) 2).indicator (fun _ => (100:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (measure_Icc_lt_top.ne))
  apply h.integrableOn.congr_fun _ measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  simp only [Module.finrank_pi, Fintype.card_fin, show 3-1=(2:ℕ) by decide, smul_eq_mul, kernel]
  by_cases hu : t ≤ 2
  · rw [indicator_of_mem (show t ∈ Set.Icc 0 2 from ⟨ht.le,hu⟩),if_pos hu]
    field_simp
  · rw [indicator_of_notMem (show t ∉ Set.Icc 0 2 from fun e => hu e.2),if_neg hu,mul_zero]

theorem majorant_integrable : Integrable majorant := by
  unfold majorant
  apply integrable_finset_sum
  intro b _
  exact (measurePreserving_sub_right MeasureTheory.volume (cornerAt b)).integrable_comp_of_integrable
    kernel_integrable

def reg (t : ℝ) (ht : 0 < t) := shape (fun _ => t) (fun _ => ht)
variable {t : ℝ}

theorem reg_row (ht : 0 < t) (p : Param) (i : Idx) :
    row (reg t ht) (point p) i = (cosh t + 1)*point p i - cosh t := by
  have aux (j : Idx) : point p j * (reg t ht).g i j =
      (if j = i then (cosh t + 1) * point p j else 0) - point p j * cosh t := by
    by_cases h : j = i
    · simp [h,reg,shape]; ring
    simp [reg,shape,h,Ne.symm h]
  simp only [row,aux,sum_sub_distrib,sum_ite_eq',Finset.mem_univ,if_true,← sum_mul,point_total,one_mul]

theorem reg_region (ht : 0 < t) : region (reg t ht) = domain (cosh t) := by
  ext p
  constructor
  · intro h i
    exact ⟨h.nonneg i,sub_nonpos.mp ((reg_row ht p i) ▸ h.cut i : (cosh t + 1)*point p i - cosh t ≤ 0)⟩
  intro h
  exact ⟨fun i => (h i).1,point_total p,fun i => by rw [reg_row ht]; exact sub_nonpos.mpr (h i).2⟩

theorem reg_density (ht : 0 < t) (p : Param) :
    density (reg t ht) p = jac (cosh t) / normQ (cosh t) p ^ 2 := by
  have hq : q (reg t ht) p = normQ (cosh t) p := by
    simp only [q,form,reg_row,normQ,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [density,hq]
  simp +decide [jac,Frame.Δ,Frame.slots,edge,reg,shape]

theorem reg_indicator (ht : 0 < t) :
    integrand (cosh t) = (region (reg t ht)).indicator (density (reg t ht)) := by
  rw [reg_region ht, funext (reg_density ht)]
  rfl

theorem jac_one : jac 1 = 4 := by
  norm_num [jac,Gram.delta,show Real.sqrt 16 = 4 by norm_num]

theorem jac_cont : Continuous jac := by unfold jac Gram.delta; fun_prop

theorem off_corners : ∀ᵐ p : Param, p ∉ Set.range cornerAt := by
  rw [ae_iff]
  simpa using (Set.finite_range cornerAt).measure_zero MeasureTheory.volume

theorem integrand_bound (ha : 1 ≤ a) (hu : a ≤ 2) (hj : jac a ≤ 10)
    (hp : p ∉ Set.range cornerAt) : ‖integrand a p‖ ≤ majorant p := by
  have hn (b : Bits) : 0 ≤ kernel ‖p - cornerAt b‖ := by unfold kernel; split <;> positivity
  by_cases h : p ∈ domain a
  · obtain ⟨b,hb,hr⟩ := near_corner ha hu h
    apply le_trans _ (single_le_sum (f := fun b => kernel ‖p - cornerAt b‖)
      (fun b _ => hn b) (mem_univ b))
    have hpos : 0 < ‖p - cornerAt b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun e => hp ⟨b,e.symm⟩))
    have hq : 0 < normQ a p := by linarith
    have hj0 : 0 ≤ jac a := sqrt_nonneg _
    change ‖integrand a p‖ ≤ kernel ‖p - cornerAt b‖
    rw [integrand,indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      kernel,if_pos hr,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg ‖p - cornerAt b‖),
      pow_le_pow_left₀ hpos.le hb 2,sq_nonneg (normQ a p)]
  rw [integrand,indicator_of_notMem h,norm_zero]
  exact sum_nonneg fun b _ => hn b

theorem eventually_domain (p : Param) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (p ∈ domain (cosh t) ↔ p ∈ domain 1) := by
  by_cases h : p ∈ domain 1
  · exact Eventually.of_forall fun t => iff_of_true (fun i => by
      have hi := (h i).2
      refine ⟨(h i).1,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left (show point p i ≤ 1 by linarith)
        (sub_nonneg.mpr (one_le_cosh t))]) h
  have hc : IsClosed {t : ℝ | p ∈ domain (cosh t)} := by
    change IsClosed {t : ℝ | ∀ i, 0 ≤ point p i ∧ (cosh t+1)*point p i ≤ cosh t}
    simp only [setOf_forall,setOf_and]
    apply isClosed_iInter
    intro i
    exact (isClosed_const).inter (isClosed_le (by fun_prop) continuous_cosh)
  have he : (0 : ℝ) ∈ {t : ℝ | p ∈ domain (cosh t)}ᶜ := by simpa
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds he)] with t ht
  exact iff_of_false ht h

theorem pointwise (hp : p ∉ Set.range cornerAt) :
    Tendsto (fun t => integrand (cosh t) p) (𝓝[>] (0:ℝ)) (𝓝 (integrand 1 p)) := by
  by_cases h : p ∈ domain 1
  · obtain ⟨b,hb,_⟩ := near_corner le_rfl (by norm_num) h
    have hpos : 0 < ‖p - cornerAt b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun e => hp ⟨b,e.symm⟩))
    have hq : 0 < normQ 1 p := by linarith
    have hn : Continuous (fun a => normQ a p) := by unfold normQ; fun_prop
    have hc : Tendsto cosh (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa using (continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [integrand,indicator_of_mem h]
    apply Tendsto.congr' _ (((jac_cont.tendsto 1).comp hc).div
      (((hn.tendsto 1).comp hc).pow 2) (by positivity))
    filter_upwards [eventually_domain p] with t ht
    rw [integrand,indicator_of_mem (ht.mpr h)]; rfl
  rw [integrand,indicator_of_notMem h]
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_domain p] with t ht
  rw [integrand,indicator_of_notMem (mt ht.mp h)]

theorem regular_limit :
    Tendsto (fun t => blockVolume (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v8) := by
  have hc : Tendsto cosh (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply Tendsto.congr' (f₁ := fun t => ∫ p, integrand (cosh t) p)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [reg_indicator ht,integral_indicator (region_compact _).measurableSet,
      blockVolume,dif_pos (show ∀ _ : Fin 6, 0 < t from fun _ => ht)]
    rfl
  apply tendsto_integral_filter_of_dominated_convergence (F := fun t => integrand (cosh t))
    (f := integrand 1) majorant _ _ majorant_integrable (off_corners.mono fun _ => pointwise)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [reg_indicator (show 0 < t from ht)]
    exact ((integrable_indicator_iff (region_compact _).measurableSet).mpr
      (density_integrable _)).aestronglyMeasurable
  filter_upwards [hc.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    ((jac_cont.tendsto 1).comp hc).eventually (gt_mem_nhds (show jac 1 < 10 by rw [jac_one]; norm_num))]
    with t ht hj
  exact off_corners.mono fun _ => integrand_bound (one_le_cosh _) ht.le hj.le

end CFMPA.Oct
