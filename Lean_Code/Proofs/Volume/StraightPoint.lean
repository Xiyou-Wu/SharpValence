import Lean_Code.Proofs.Volume.StraightCone
import Lean_Code.Proofs.Descent.StraightTile

/-! A future timelike vector defines a point of the developed region. -/
noncomputable section
namespace CFMPA.Straight
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open scoped Classical

variable {I : Type} {n : I → V4} (hn : WallNormals n)
  (hlt : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1)
  (L : Idx → I) (f : Cell → wallRegion n) (x : Cell)

include hn in
theorem raw_dot : lorentz (raw L f x) (f x).val.val ≤ -capWeight L x := by
  rw [raw,lorentz_add,lorentz_scale,(f x).val.property.1,mix_dot]
  have h (i : Idx) : weight L f x i * lorentz (n (L i)) (f x).val.val ≤ 0 := by
    rw [lorentz_swap]
    exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg hn L f x _) ((f x).property _)
  linarith only [Finset.sum_nonpos (s:=Finset.univ) fun i _ => h i]

include hn hlt in
theorem raw_negative : lorentz (raw L f x) (raw L f x) < 0 := by
  let z := raw L f x
  have he : lorentz z z = (∑ i, weight L f x i * lorentz (n (L i)) z) +
      capWeight L x * lorentz z (f x).val.val := by
    change lorentz (mix n L (weight L f x) + capWeight L x • (f x).val.val) z = _
    rw [lorentz_add,lorentz_scale,lorentz_swap (f x).val.val,mix_dot]
  have hb (i : Idx) : weight L f x i * lorentz (n (L i)) z ≤ 0 := by
    rw [lorentz_swap]
    exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg hn L f x _) (raw_wall hn L f x _)
  rw [he]
  rcases (over_nonneg L x).eq_or_lt with hh | hh
  · rw [← hh,zero_mul,add_zero]
    obtain ⟨i,hi,hu⟩ := strict_slot hn hlt L f x hh.symm
    exact Finset.sum_neg' (fun j _ => hb j) ⟨i,Finset.mem_univ _,
      mul_neg_of_pos_of_neg hi ((lorentz_swap _ _).trans_lt hu)⟩
  · exact add_neg_of_nonpos_of_neg (Finset.sum_nonpos fun i _ => hb i)
      (mul_neg_of_pos_of_neg hh ((raw_dot hn L f x).trans_lt (neg_neg_of_pos hh)))

theorem future {v : V4} (u : H) (hv : lorentz v v < 0) (h : lorentz v u.val ≤ 0) :
    0 < v 0 := by
  let z := u.val
  have hp : 0 < z 0 := u.property.2
  have hq : lorentz z z = -1 := u.property.1
  have id : 2 * z 0 * v 0 * (-lorentz v z) + (z 0)^2 * lorentz v v - (v 0)^2 =
      (v 0*z 1-z 0*v 1)^2 + (v 0*z 2-z 0*v 2)^2 + (v 0*z 3-z 0*v 3)^2 := by
    unfold lorentz at *
    linear_combination -(v 0)^2 * hq
  have hh : 0 < 2 * z 0 * v 0 * (-lorentz v z) := by
    linarith only [id,mul_neg_of_pos_of_neg (sq_pos_of_pos hp) hv,
      sq_nonneg (v 0),sq_nonneg (v 0*z 1-z 0*v 1),sq_nonneg (v 0*z 2-z 0*v 2),
      sq_nonneg (v 0*z 3-z 0*v 3)]
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hh (neg_nonneg.mpr h)) (by positivity)

def scale := (Real.sqrt (-lorentz (raw L f x) (raw L f x)))⁻¹

include hn hlt in
theorem scale_pos : 0 < scale L f x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (raw_negative hn hlt L f x)))

def F (hn : WallNormals n) (hlt : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1) (L : Idx → I) (f : Cell → wallRegion n) (x : Cell) : wallRegion n := by
  have hu := raw_negative hn hlt L f x
  have hp := scale_pos hn hlt L f x
  refine ⟨⟨scale L f x • raw L f x,?_,?_⟩,?_⟩
  · rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two,scale,inv_pow,
      Real.sq_sqrt (neg_nonneg.mpr hu.le)]
    field_simp [hu.ne]
  · rw [Pi.smul_apply,smul_eq_mul]
    exact mul_pos hp (future (f x).val hu ((raw_dot hn L f x).trans
      (neg_nonpos.mpr (over_nonneg L x))))
  · intro i
    rw [lorentz_scale]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (raw_wall hn L f x i)

theorem cut (i : Idx) (hi : row Kernel.standard x.val i = 0) :
    (F hn hlt L f x).val ∈ plane (n (L i)) := by
  rw [Kernel.standard_row,show Kernel.mass x.val = 1 from x.property.total] at hi
  have hu : 2/3 ≤ mass L x (L i) := by
    refine le_trans (b:=if L i = L i then x.val i else 0) (by simp; linarith) ?_
    exact Finset.single_le_sum (f:=fun j => if L j = L i then x.val j else 0)
      (fun j _ => by dsimp; split; exact x.property.nonneg j; exact le_rfl) (Finset.mem_univ i)
  change lorentz (scale L f x • raw L f x) (n (L i)) = 0
  rw [lorentz_scale,raw_plane hn L f x hu,mul_zero]

theorem unforced (h : capWeight L x = 0) :
    ∃ y : Vec, (∀ i, 0 ≤ y i) ∧ (F hn hlt L f x).val.val = mix n L y := by
  refine ⟨fun i => scale L f x * weight L f x i,
    fun i => mul_nonneg (scale_pos hn hlt L f x).le (weight_nonneg hn L f x i),?_⟩
  change scale L f x • raw L f x = _
  rw [raw,h,zero_smul,add_zero]
  simp only [mix,Finset.smul_sum,mul_smul]

theorem tile (hi : Function.Injective L) :
    ∃ t : Tile n, t.label = L ∧ ∀ x, (F hn hlt L f x).val ∈ Set.range (t.point hn) := by
  obtain ⟨t,hl,ht⟩ := tile_aux hn hlt L hi
  refine ⟨t,hl,fun x => ?_⟩
  have hz : capWeight L x = 0 := by
    have hu := (Kernel.standard_block _).mp x.property
    unfold capWeight
    exact Finset.sum_eq_zero fun i _ => by
      rw [mass_inj L x hi i,max_eq_right (by linarith [hu.2.2 i] :
        3*x.val i-2 ≤ 0),mul_zero]
  obtain ⟨y,hy,he⟩ := unforced hn hlt L f x hz
  exact ht _ y hy he (F hn hlt L f x).property

theorem span_or_wall : (F hn hlt L f x).val.val ∈ Submodule.span ℝ (Set.range (n ∘ L)) ∨
    ∃ i, (F hn hlt L f x).val ∈ plane (n i) := by
  by_cases hh : ∀ i, mass L x i ≤ 2/3
  · left
    obtain ⟨y,_,he⟩ := unforced hn hlt L f x (over_zero L x hh)
    rw [he,mix]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  push Not at hh
  obtain ⟨a,ha⟩ := hh
  right
  refine ⟨a,?_⟩
  change lorentz (scale L f x • raw L f x) (n a) = 0
  rw [lorentz_scale,raw_plane hn L f x ha.le,mul_zero]

end CFMPA.Straight
