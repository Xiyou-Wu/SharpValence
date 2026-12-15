import Lean_Code.Proofs.Volume.StraightPoint

/-! Continuity and equivariance of repeated-wall straightening.
Only labels on the support of a point are compared, so this applies
to the common face of any two marked blocks. -/
noncomputable section
namespace CFMPA.Straight
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open scoped Classical

variable {I : Type} {n : I → V4} (hn : WallNormals n)
  (hlt : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1)
  (L : Idx → I) (f : Cell → wallRegion n) (x : Cell)

theorem mass_cont (a : I) : Continuous (fun x => mass L x a) := by
  unfold mass
  refine continuous_finset_sum _ fun i _ => ?_
  by_cases h : L i = a
  · simp only [h,↓reduceIte]
    exact (continuous_apply i).comp continuous_subtype_val
  simp only [h,↓reduceIte]
  exact continuous_const

theorem raw_cont (hf : Continuous f) : Continuous (raw L f) := by
  have hm := mass_cont L
  have hv (i : Idx) : Continuous (fun x : Cell => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hc : Continuous (capWeight L) :=
    continuous_finset_sum _ fun i _ => (hv i).mul (((continuous_const.mul
      (hm (L i))).sub continuous_const).max continuous_const)
  have hb : Continuous (base L f) :=
    (continuous_finset_sum _ fun i _ => (hv i).smul (continuous_const (y:=n (L i)))).add
      (hc.smul (continuous_subtype_val.comp (continuous_subtype_val.comp hf)))
  have hr (a : I) : Continuous (fun x => corr L f x a) := by
    have he : Continuous (fun x => excess (mass L x a)) :=
      ((continuous_const.mul (hm a)).sub continuous_const).max continuous_const
    have hh : Continuous (fun x => lorentz (base L f x) (n a)) :=
      (show Continuous (fun v : V4 => lorentz v (n a)) by unfold lorentz; fun_prop).comp hb
    exact he.neg.add ((continuous_const.min (continuous_const.mul he)).mul (he.sub hh))
  have hw (i : Idx) : Continuous (fun x => weight L f x i) := by
    unfold weight
    have hu (x : Cell) : max (mass L x (L i)) (1/2) ≠ 0 :=
      ne_of_gt ((show (0:ℝ) < 1/2 by norm_num).trans_le (le_max_right _ _))
    exact (hv i).mul (continuous_const.add
      ((hr (L i)).div ((hm (L i)).max continuous_const) hu))
  unfold raw mix
  fun_prop

theorem continuous_F (hf : Continuous f) : Continuous (F hn hlt L f) := by
  have hr := raw_cont L f hf
  have hs : Continuous (scale L f) := by
    refine Continuous.inv₀ ?_ fun u => ne_of_gt
      (Real.sqrt_pos.mpr (neg_pos.mpr (raw_negative hn hlt L f u)))
    unfold lorentz
    fun_prop
  exact ((hs.smul hr).subtype_mk _).subtype_mk _

include hn in
theorem normals_injective : Function.Injective n := by
  intro i j h
  by_contra he
  have hh := (hn.2 _ _ he).1
  rw [h,hn.1] at hh
  norm_num at hh

set_option maxHeartbeats 600000 in
theorem equiv (L' : Idx → I) (f' : Cell → wallRegion n) (x' : Cell)
    (G : V4 ≃ₗ[ℝ] V4) (hG : ∀ a b, lorentz (G a) (G b) = lorentz a b)
    (σ : Equiv.Perm Idx) (hx : ∀ i, x'.val (σ i) = x.val i)
    (hL : ∀ i, x.val i ≠ 0 → G (n (L i)) = n (L' (σ i)))
    (hf : G (f x).val.val = (f' x').val.val) :
    G (F hn hlt L f x).val.val = (F hn hlt L' f' x').val.val := by
  have hm (i : Idx) (hi : x.val i ≠ 0) : mass L' x' (L' (σ i)) = mass L x (L i) := by
    unfold mass
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx]
    by_cases hj : x.val j = 0
    · simp [hj]
    have he : L' (σ j) = L' (σ i) ↔ L j = L i := by
      rw [← (normals_injective hn).eq_iff,← hL _ hj,← hL _ hi,G.injective.eq_iff,
        (normals_injective hn).eq_iff]
    simp only [he]
  have ho : capWeight L' x' = capWeight L x := by
    unfold capWeight
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx]
    by_cases hi : x.val i = 0
    · simp [hi]
    rw [hm _ hi]
  have ha : G (mix n L x.val) = mix n L' x'.val := by
    unfold mix
    rw [map_sum,← Equiv.sum_comp σ (fun i => x'.val i • n (L' i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx,map_smul]
    by_cases hi : x.val i = 0
    · simp [hi]
    rw [hL _ hi]
  have hb : G (base L f x) = base L' f' x' := by
    rw [base,base,map_add,ha,map_smul,ho,hf]
  have hc (i : Idx) (hi : x.val i ≠ 0) :
      corr L' f' x' (L' (σ i)) = corr L f x (L i) := by
    simp only [corr,hm _ hi,← hL _ hi,← hb,hG]
  have hw : G (mix n L (weight L f x)) = mix n L' (weight L' f' x') := by
    unfold mix
    rw [map_sum,← Equiv.sum_comp σ (fun i => weight L' f' x' i • n (L' i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    by_cases hi : x.val i = 0
    · simp [weight,hx,hi]
    simp only [weight,hx,hL _ hi,hm _ hi,hc _ hi]
  have hr : G (raw L f x) = raw L' f' x' := by
    rw [raw,raw,map_add,hw,map_smul,ho,hf]
  change G (scale L f x • raw L f x) = scale L' f' x' • raw L' f' x'
  rw [map_smul,scale,scale,← hr,hG]

end CFMPA.Straight
