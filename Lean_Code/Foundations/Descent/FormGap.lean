import Lean_Code.Foundations.Descent.ChangeControl

namespace CFMP7.Descent.Rigidity
open CFMP7.Realization CFMP7.Kernel CFMP7.Frame
noncomputable section

def formGap (A : Realization.Gram) (x u : Vec) :=
  (form A x u)^2 - form A x x * form A u u

theorem formGap_pos {A : Realization.Gram} (h : Ordinary A) {x u : Vec}
    (hx : Block A x) (hu : mass u = 0) (hn : ‖u‖ = 1) : 0 < formGap A x u := by
  let t := form A x u / form A x x
  let w := u - scale t x
  have ht := timelike hx
  have eq : t * form A x x = form A x u := div_mul_cancel₀ _ ht.ne
  have orth : form A w x = 0 := by
    rw [show w = u-scale t x from rfl,Hyperbolic.fsub,Hyperbolic.fscale,eq,form_symm]
    ring
  let y : H := ⟨embed A ⟨x,hx⟩,hyperboloid h _⟩
  have hperp : Spec.lorentz (coords (slots A) w) y.val = 0 := by
    change Spec.lorentz _ (coords (slots A) (Realization.normalize A x)) = _
    rw [coords_form h,form_symm,Realization.normalize,Hyperbolic.fscale,form_symm A x w,orth,mul_zero]
  have hw : w ≠ 0 := by
    intro he
    have hu' := sub_eq_zero.mp he
    have hh := congrArg mass hu'
    simp only [mass,scale,← Finset.mul_sum,hx.total,mul_one] at hh
    have hz : t = 0 := hh.symm.trans hu
    have hz' : u = 0 := hu'.trans (by funext i; simp [scale,hz])
    rw [hz',norm_zero] at hn
    exact zero_ne_one hn
  have hh : 0 < form A w w := by
    obtain ⟨hn',he⟩ := tangent_positive y _ hperp
    rw [coords_form h] at hn' he
    refine hn'.lt_of_ne fun hz => hw ?_
    have inj := coords_injective (slots_pos A) (show 0 < Δ (slots A) from h)
    apply inj
    exact (he hz.symm).trans (map_zero (linear (slots A))).symm
  have hw' : 0 < (-form A x x) * form A w w := mul_pos (neg_pos.mpr ht) hh
  unfold w at hw'
  rw [form_difference,form_scale,form_symm A u (scale t x),Hyperbolic.fscale] at hw'
  unfold formGap
  nlinarith [congrArg (fun z : ℝ => z^2) eq,congrArg (fun z => z*form A x u) eq]

namespace GapCompact

abbrev Args := Readout × Vec × Vec

def mat (q : Readout) (i j : Idx) := Gram.matrix (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) i j

def bil (q : Readout) (x y : Vec) : ℝ := ∑ i, x i * ∑ j, y j * mat q i j

def gap (z : Args) := (bil z.1 z.2.1 z.2.2)^2 -
  bil z.1 z.2.1 z.2.1 * bil z.1 z.2.2 z.2.2

def domain (b : ℝ) : Set Args :=
  (shapeSet b ×ˢ (Set.Icc (0:Vec) (fun _ => 1) ×ˢ Metric.sphere (0:Vec) 1)) ∩
    ({z | mass z.2.1 = 1} ∩ {z | mass z.2.2 = 0} ∩
      ⋂ i, {z | ∑ j, z.2.1 j * mat z.1 i j ≤ 0})

theorem mat_cont (i j : Idx) : Continuous (fun q => mat q i j) := by
  fin_cases i <;> fin_cases j <;> simp [mat,Gram.matrix] <;> fun_prop

theorem domain_compact (b : ℝ) : IsCompact (domain b) := by
  have hc : Continuous mass := by unfold mass;fun_prop
  refine ((shapeSet_compact b).prod (isCompact_Icc.prod (isCompact_sphere _ _))).inter_right ?_
  refine ((isClosed_eq (hc.comp continuous_snd.fst) continuous_const).inter
    (isClosed_eq (hc.comp continuous_snd.snd) continuous_const)).inter (isClosed_iInter ?_)
  intro i
  exact isClosed_le (continuous_finset_sum _ (fun j _ =>
    ((continuous_apply j).comp continuous_snd.fst).mul ((mat_cont i j).comp continuous_fst)))
    continuous_const

theorem gap_cont : Continuous gap := by
  have h (i j : Idx) : Continuous (fun z : Args => mat z.1 i j) := (mat_cont i j).comp continuous_fst
  unfold gap bil
  fun_prop

theorem bil_eq (A : Realization.Gram) (x y : Vec) :
    bil (slots A) x y = form A x y := by
  have h : mat (slots A) = A.g := (matrix_entries A).symm
  simp only [bil,h,form,row]

theorem data {b : ℝ} (hb : 1 < b) {z : Args} (hz : z ∈ domain b) :
    ∃ A : Realization.Gram, slots A = z.1 ∧ Ordinary A ∧ Block A z.2.1 := by
  let q := z.1
  have hq (i) : 1 < q i := hb.trans_le (hz.1.1.1.1 i)
  have diag (i) : mat q i i = 1 := by fin_cases i <;> rfl
  have sym (i j) : mat q i j = mat q j i := by fin_cases i <;> fin_cases j <;> rfl
  have off (i j) (ne : i ≠ j) : mat q i j < -1 := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact neg_lt_neg (hq 0) | exact neg_lt_neg (hq 1) | exact neg_lt_neg (hq 2) | exact neg_lt_neg (hq 3) | exact neg_lt_neg (hq 4) | exact neg_lt_neg (hq 5)
  let A : Realization.Gram := ⟨mat q,diag,sym,off⟩
  have he : slots A = q := by
    funext i
    fin_cases i <;> simp [slots,A,edge,mat,Gram.matrix]
  refine ⟨A,he,?_,hz.1.2.1.1,hz.2.1.1,fun i => Set.mem_iInter.mp hz.2.2 i⟩
  change 0 < Δ (slots A)
  rw [he]
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3000) hz.1.1.2

end GapCompact
end
end CFMP7.Descent.Rigidity
