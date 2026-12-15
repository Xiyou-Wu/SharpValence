import Lean_Code.Proofs.Family.Weak
import Lean_Code.Proofs.Volume.StraightData

/-! A compact quotient by a finite collection of truncated block shapes
prevents two developed boundary planes from being asymptotic. -/
noncomputable section
namespace CFMPA.Family.Weak.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
variable {T : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}

private theorem asymptotic {a b : V4} (ha : lorentz a a = 1) (hb : lorentz b b = 1)
    (hu : 0 < a 0 + b 0) (he : lorentz a b = -1) (C : ℝ) :
    ∃ x : H, x ∈ plane a ∧ -1 < C * lorentz x.val b := by
  let u := a + b
  let v := Frame.pole + a 0 • a
  let t := C^2 * u 0
  let w := v + t • u
  have hp (z : V4) : lorentz Frame.pole z = -z 0 := by simp [lorentz,Frame.pole]
  have hu' : 0 < u 0 := hu
  have hwa : lorentz w a = 0 := by
    unfold w v u
    rw [lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_add,hp,ha,
      lorentz_swap b a,he]
    ring
  have hwb : lorentz w b = -u 0 := by
    unfold w v u
    rw [lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_add,hp,hb,he]
    simp only [Pi.add_apply]; ring
  have hw0 : w 0 = 1 + (a 0)^2 + t * u 0 := by rw [sq]; rfl
  have hw : (C * u 0)^2 < -lorentz w w := by
    conv_rhs => enter [1,1]; unfold w v
    rw [lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,hp,
      lorentz_swap a,hwa,lorentz_swap u]
    have hwu : lorentz w u = -u 0 := by
      conv_lhs => rhs; unfold u
      rw [lorentz_swap,lorentz_add,lorentz_swap a,lorentz_swap b,hwa,hwb,zero_add]
    rw [hwu,hw0]
    unfold t
    nlinarith [sq_nonneg (C * u 0),sq_nonneg (a 0)]
  have hw' : 0 < -lorentz w w := lt_of_le_of_lt (sq_nonneg _) hw
  let s := (Real.sqrt (-lorentz w w))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hw')
  have ht : 0 ≤ t := mul_nonneg (sq_nonneg _) hu'.le
  have htime : 0 < w 0 := by rw [hw0]; positivity
  have hh : lorentz (s • w) (s • w) = -1 := by
    rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
    unfold s
    rw [inv_pow,Real.sq_sqrt hw'.le]
    field_simp [(neg_pos.mp hw').ne]
  refine ⟨⟨_,hh,mul_pos hs htime⟩,?_,?_⟩
  · change lorentz (s • w) a = 0
    rw [lorentz_scale,hwa,mul_zero]
  · change -1 < C * lorentz (s • w) b
    rw [lorentz_scale,hwb]
    have hl := lt_of_le_of_lt (le_abs_self (C * u 0))
      (show |C * u 0| < Real.sqrt (-lorentz w w) by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hw)
    have hsl := mul_lt_mul_of_pos_left hl hs
    rw [show s * Real.sqrt (-lorentz w w) = 1 from
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hw').ne'] at hsl
    linarith

private theorem scale_bound [Fintype T] (A : T → Realization.Gram) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : T, ∀ x : Piece (A b),
      Real.sqrt (-form (A b) x.val x.val) ≤ C := by
  have hb (b : T) : ∃ c : ℝ, ∀ x : Piece (A b),
      Real.sqrt (-form (A b) x.val x.val) ≤ c := by
    let f (x : Piece (A b)) := Real.sqrt (-form (A b) x.val x.val)
    have hf : Continuous f := by
      have hc : Continuous (fun p : Vec => form (A b) p p) := by unfold form row; fun_prop
      exact (hc.comp continuous_subtype_val).neg.sqrt
    obtain ⟨c,hc⟩ := (isCompact_range hf).bddAbove
    exact ⟨c,fun x => hc ⟨x,rfl⟩⟩
  choose c hc using hb
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun b x => (hc b x).trans ((hC ⟨b,rfl⟩).trans (le_max_left _ _))⟩

theorem strict [Fintype T] (M : Model c d) (i j : M.I) (hne : i ≠ j) :
    lorentz (M.n i) (M.n j) < -1 := by
  refine ((M.hn.2 _ _ hne).1).lt_of_ne fun he => ?_
  obtain ⟨C,hC,hb⟩ := scale_bound A
  obtain ⟨x,hx,hs⟩ := asymptotic (M.hn.1 i) (M.hn.1 j) (M.hn.2 _ _ hne).2 he C
  obtain ⟨k,y,rfl⟩ := M.cover _ (M.hn.boundary.2 i hx)
  obtain ⟨r,hr,_⟩ := ((M.t k).mem_plane M.hn y i).mp hx
  have ne (l) : (M.t k).label l ≠ j := by
    intro hl
    have neq : r ≠ l := fun e => hne (hr.symm.trans (e ▸ hl))
    rw [← hr,← hl,(M.t k).product] at he
    exact ((M.t k).A.off r l neq).ne he
  let D := Real.sqrt (-form (M.t k).A y.val y.val)
  have hD : 0 < D := Real.sqrt_pos.mpr (neg_pos.mpr (timelike y.property))
  have bd : D ≤ C := by
    have aux (B : Realization.Gram) (heq : B = A (M.base k)) (z : Piece B) :
        Real.sqrt (-form B z.val z.val) ≤ C := by subst B; exact hb _ _
    exact aux _ (M.eq k) y
  have hl : lorentz ((M.t k).F y.val) (M.n j) ≤ -1 := by
    rw [(M.t k).expansion]
    change lorentz (Straight.mix M.n (M.t k).label y.val) _ ≤ _
    rw [Straight.mix_dot]
    calc
      _ ≤ ∑ l, y.val l * (-1) := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (M.hn.2 _ _ (ne l)).1 (y.property.nonneg l)
      _ = -1 := by rw [← Finset.sum_mul,y.property.total,one_mul]
  change -1 < C * lorentz ((M.t k).F (D⁻¹ • y.val)) (M.n j) at hs
  rw [map_smul,lorentz_scale,← mul_assoc] at hs
  have hcd : 1 ≤ C * D⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hD).mpr bd
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ C * D⁻¹ by positivity)]

end CFMPA.Family.Weak.Model

namespace CFMPA.Kojima.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
variable {T : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}

theorem strict [Fintype T] (M : Model c d) (i j : M.I) (hne : i ≠ j) :
    lorentz (M.n i) (M.n j) < -1 :=
  Family.Weak.Model.strict (c := c) (d := d)
    ⟨M.I,M.J,M.n,M.hn,M.t,M.base,M.eq,M.ord,M.sep,M.decomp.cover,M.decomp.finite,M.π,M.proj⟩
      i j hne

end CFMPA.Kojima.Model
