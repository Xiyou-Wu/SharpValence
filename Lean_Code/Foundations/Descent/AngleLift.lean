import Lean_Code.Foundations.Descent.AngleLiftStrip

namespace CFMP7.Descent.LogDisk
open Real Set
noncomputable section

namespace AngleLift

theorem polar {z : ℂ} (hz : z ≠ 0) : site (log ‖z‖) z.arg = z := by
  rw [site_exp,← Complex.log_re,← Complex.log_im]
  exact Complex.exp_log hz

theorem descend (L : ℝ) {disp : ℝ × ℝ → ℝ} (hd : Continuous disp)
    (hp : ∀ x, Function.Periodic (fun y => disp (x,y)) (2*π)) :
    ∃ v : ℂ → ℝ, ContinuousOn v (band L) ∧ ∀ x y, v (site x y) = disp (x,y) := by
  let v := fun z : ℂ => disp (log ‖z‖,z.arg)
  have hv (x y : ℝ) : v (site x y) = disp (x,y) := by
    have nz : site x y ≠ 0 := norm_pos_iff.mp (by rw [site_norm]; exact exp_pos x)
    have eq := polar nz
    rw [site_norm,log_exp] at eq
    obtain ⟨num,hn⟩ := site_fiber eq
    dsimp only [v]
    rw [site_norm,log_exp,hn]
    exact (hp x).int_mul num y
  let coords := fun pt : Icc (0 : ℝ) L × Icc (-π) π => (pt.1.val,pt.2.val)
  have hcoords : Continuous coords :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  let proj : Icc (0 : ℝ) L × Icc (-π) π → band L := fun pt =>
    ⟨site pt.1.val pt.2.val,site_mem_iff.mpr pt.1.property⟩
  have hc : Continuous proj := (continuous_site hcoords.fst hcoords.snd).subtype_mk _
  have hs : Function.Surjective proj := by
    intro z
    have pos : 0 < ‖z.val‖ := zero_lt_one.trans_le z.property.1
    have hx : log ‖z.val‖ ∈ Icc 0 L :=
      ⟨log_nonneg z.property.1,(log_le_iff_le_exp pos).mpr z.property.2⟩
    have hy : z.val.arg ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
    exact ⟨(⟨_,hx⟩,⟨_,hy⟩),Subtype.ext (polar (norm_pos_iff.mp pos))⟩
  refine ⟨v,continuousOn_iff_continuous_restrict.mpr ?_,hv⟩
  apply (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr
  exact (hd.comp hcoords).congr fun pt => (hv pt.1.val pt.2.val).symm

end AngleLift

open AngleLift
variable {I : Type} {L : ℝ} {c : I → ℂ} {r : I → ℝ} {f g : ℂ → ℂ}

theorem angle_lift (hf : ContinuousOn f (band L)) (hn : ∀ z ∈ band L, f z ≠ 0)
    (inner : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = 1) (inj : InjOn f {z : ℂ | ‖z‖ = 1}) :
    ∃ (rev : Bool) (v : ℂ → ℝ), ContinuousOn v (band L) ∧
      ∀ x y, x ∈ Icc 0 L →
        site (log ‖f (site x y)‖) (y + v (site x y)) = orient rev (f (site x y)) := by
  rcases le_or_gt 0 L with hL | hL
  · obtain ⟨rev,disp,hd,hp,he⟩ := oriented_strip hL hf hn inner inj
    obtain ⟨v,hv,eq⟩ := AngleLift.descend L hd hp
    refine ⟨rev,v,hv,fun x y hx => ?_⟩
    rw [eq]
    exact he x y hx
  exact ⟨false,fun _ => 0,continuousOn_const,fun _ _ hx => (hL.not_ge (hx.1.trans hx.2)).elim⟩

theorem Carpet.angle_lift_of_extension (hc : Carpet L c r)
    (hf : ContinuousOn f (band L)) (hn : ∀ z ∈ band L, f z ≠ 0)
    (agree : EqOn f g (residual L c r))
    (inner : ∀ z ∈ residual L c r, ‖z‖ = 1 → ‖g z‖ = 1) (inj : InjOn g (residual L c r)) :
    ∃ (rev : Bool) (v : ℂ → ℝ), ContinuousOn v (residual L c r) ∧
      ∀ x y, site x y ∈ residual L c r →
        site (log ‖g (site x y)‖) (y + v (site x y)) = orient rev (g (site x y)) := by
  have inside : residual L c r ⊆ band L := fun _ hz => ⟨hz.1,hz.2.1⟩
  have rim : {z : ℂ | ‖z‖ = 1} ⊆ residual L c r := by
    intro z hz
    change ‖z‖ = 1 at hz
    exact ⟨hz.ge,hz.le.trans (one_le_exp_iff.mpr hc.pos.le),
      fun idx => le_of_not_gt fun hlt => hz.not_gt (hc.inside idx hlt).1⟩
  have image (z : ℂ) (hz : ‖z‖ = 1) : ‖f z‖ = 1 := by
    rw [agree (rim hz)]
    exact inner z (rim hz) hz
  have one : InjOn f {z : ℂ | ‖z‖ = 1} := by
    intro z hz w hw he
    rw [agree (rim hz),agree (rim hw)] at he
    exact inj (rim hz) (rim hw) he
  obtain ⟨rev,v,hv,he⟩ := angle_lift hf hn image one
  refine ⟨rev,v,hv.mono inside,fun x y hz => ?_⟩
  rw [← agree hz]
  exact he x y (site_mem_iff.mp (inside hz))

theorem Carpet.angle_lift_homeo (hc : Carpet L c r) {target : Set ℂ}
    (move : residual L c r ≃ₜ target) (inner : ∀ z, ‖z.val‖ = 1 → ‖(move z).val‖ = 1)
    (hf : ContinuousOn f (band L)) (hn : ∀ z ∈ band L, f z ≠ 0)
    (agree : ∀ z : residual L c r, f z.val = (move z).val) :
    ∃ (rev : Bool) (v : ℂ → ℝ), ContinuousOn v (residual L c r) ∧
      ∀ x y (hz : site x y ∈ residual L c r),
        site (log ‖(move ⟨site x y,hz⟩).val‖) (y + v (site x y)) = orient rev (move ⟨site x y,hz⟩).val := by
  have eq : EqOn f (ambient move) (residual L c r) := by
    intro z hz
    rw [ambient_eq move hz]
    exact agree ⟨z,hz⟩
  have ends (z) (hz : z ∈ residual L c r) : ‖z‖ = 1 → ‖ambient move z‖ = 1 := by
    rw [ambient_eq move hz]
    exact inner ⟨z,hz⟩
  have inj : InjOn (ambient move) (residual L c r) := by
    intro z hz w hw he
    rw [ambient_eq move hz,ambient_eq move hw] at he
    exact congrArg Subtype.val (move.injective (Subtype.ext he))
  obtain ⟨rev,v,hv,he⟩ := hc.angle_lift_of_extension hf hn eq ends inj
  refine ⟨rev,v,hv,fun x y hz => ?_⟩
  simpa only [ambient_eq move hz] using he x y hz

end
end CFMP7.Descent.LogDisk
