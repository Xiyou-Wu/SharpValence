import Lean_Code.Proofs.Family.ObserverArcs
import Lean_Code.Interfaces.TargetTurn

/-! R2 §§4–7. Transport of all observations in a marked target back
to its original hyperboloid, including the radial maps on complete
planes. The same observer realizes all of the late turns. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open Set Filter Topology
variable {W : Type} {n : W → V4} {a b c : W} (p : Poles n a b)

private theorem time_pair (u z : V4) (hu : 0 < u 0) (hn : lorentz u u ≤ 0)
    (hz : lorentz z z = -1) : 0 < z 0 ↔ lorentz z u < 0 := by
  have E : 2 * u 0 * z 0 * (-lorentz z u) + z 0^2 * lorentz u u - u 0^2 =
      (u 0*z 1-z 0*u 1)^2+(u 0*z 2-z 0*u 2)^2+(u 0*z 3-z 0*u 3)^2 := by
    unfold lorentz at *
    linear_combination -(u 0)^2*hz
  have e : 0 < 2 * u 0 * z 0 * (-lorentz z u) := by
    linarith only [E,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (z 0)) hn,sq_pos_of_pos hu,
      sq_nonneg (u 0*z 1-z 0*u 1),sq_nonneg (u 0*z 2-z 0*u 2),sq_nonneg (u 0*z 3-z 0*u 3)]
  exact ⟨fun h => neg_pos.mp (pos_of_mul_pos_right e (by positivity)),
    fun h => pos_of_mul_pos_right (pos_of_mul_pos_left e (neg_nonneg.mpr h.le)) (by positivity)⟩

theorem Poles.time_iff (hn : WallNormals n) (z : V4) (hz : lorentz z z = -1) :
    0 < p.M.mulVec z 0 ↔ 0 < z 0 := by
  have ne : a ≠ b := by
    intro e
    have := p.apart
    rw [e,hn.1] at this
    norm_num at this
  let u := n a + n b
  have hp : 0 < u 0 := (hn.2 _ _ ne).2
  have hq : 0 < p.M.mulVec u 0 := by
    rw [Matrix.mulVec_add]
    exact ((p.aligned_hn hn).2 _ _ ne).2
  have hu : lorentz u u ≤ 0 := by
    unfold u
    rw [lorentz_add,lorentz_swap (n a) _,lorentz_swap (n b) _,lorentz_add,lorentz_add,hn.1,hn.1]
    linarith [p.apart,lorentz_swap (n a) (n b)]
  rw [time_pair _ _ hq ((p.iso _ _).trans_le hu) ((p.iso _ _).trans hz),
    time_pair _ _ hp hu hz,p.iso]

def Poles.alignment (hn : WallNormals n) : CFMP7.Descent.Rigidity.H ≃ₜ CFMP7.Descent.Rigidity.H :=
  let f := p.M.mulVec
  let g := p.M⁻¹.mulVec
  have el (z : V4) : g (f z) = z := by
    unfold g f
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (by rw [p.det]; exact isUnit_one),
      Matrix.one_mulVec]
  have er (z : V4) : p.M.mulVec (g z) = z := by
    unfold g
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (by rw [p.det]; exact isUnit_one),
      Matrix.one_mulVec]
  have valid (x : CFMP7.Descent.Rigidity.H) : lorentz (g x.val) (g x.val) = -1 := by
    rw [← p.iso,er]; exact x.property.1
  { toFun := fun x => ⟨f x.val,(p.iso _ _).trans x.property.1,
      (p.time_iff hn _ x.property.1).mpr x.property.2⟩
    invFun := fun x => ⟨g x.val,valid x,(p.time_iff hn _ (valid x)).mp (by
      rw [er];exact x.property.2)⟩
    left_inv := fun x => Subtype.ext (el _)
    right_inv := fun x => Subtype.ext (er _)
    continuous_toFun := (p.M.mulVecLin.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (p.M⁻¹.mulVecLin.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _ }

theorem Poles.alignment_inside (hn : WallNormals n) {x : CFMP7.Descent.Rigidity.H} (hx : x ∈ interior (wallRegion n)) :
    p.Inside (p.alignment hn x) := by
  intro i
  exact (p.iso _ _).trans_lt ((interior_subset hx i).lt_of_ne (fun he => wall_not_int (hn.1 i) he hx))

theorem Poles.original_view (hn : WallNormals n) (x y : CFMP7.Descent.Rigidity.H) :
    p.view (p.alignment hn x) (p.alignment hn y) = p.screen (p.M.mulVec (Poles.endVec x y)) := by
  have h : hypDist (p.alignment hn y) (p.alignment hn x) = hypDist y x := by
    unfold hypDist
    exact congrArg (fun z => CFMP7.Hyperbolic.invCosh (-z)) (p.iso _ _)
  rw [Poles.view,Poles.endVec,Poles.endVec,Poles.rayCoeff,h,Matrix.mulVec_add,Matrix.mulVec_smul]
  rfl

theorem Poles.original_chart (hn : WallNormals n) {x : CFMP7.Descent.Rigidity.H} (hx : x ∈ interior (wallRegion n))
    (hc : Off a b c) :
    ∃ e : ↥(plane (n c)) ≃ₜ Metric.ball (p.z c) (p.radius c),
      ∀ z, (e z).val = p.screen (p.M.mulVec (Poles.endVec x z.val)) := by
  have h (z : CFMP7.Descent.Rigidity.H) : z ∈ plane (n c) ↔ p.alignment hn z ∈ plane (p.vec c) :=
    (p.iso z.val (n c)).symm.congr_left
  let e : ↥(plane (n c)) ≃ₜ ↥(plane (p.vec c)) := (p.alignment hn).subtype h
  refine ⟨e.trans (p.wallChart hn hc (p.alignment_inside hn hx)),fun z => ?_⟩
  exact (p.wallChart_apply hn hc _ (e z)).trans (p.original_view hn _ _)

end CFMPA.Quant.Axis

namespace CFMPA.Descent.Marking.MetricTarget
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Filter Topology Set
open CFMPA.Quant.Axis
variable {W J : Type} {n : W → V4} {hn : WallNormals n} {t : J → Tile n} {j : J}
    {a : Equiv.Perm Idx} {δ : ℝ}

theorem ObservedTurn.original (h : ObservedTurn hn t j a δ) :
    let v := (t j).label ∘ a
    ∀ (p : Poles n (v 0) (v 1)) (x : CFMP7.Descent.Rigidity.H), x ∈ interior (wallRegion n) →
      let o := p.alignment hn x
      (∀ y : CFMP7.Descent.Rigidity.H, p.view o y = p.screen (p.M.mulVec (Poles.endVec x ((p.alignment hn).symm y)))) ∧
      (∀ i, Off (v 0) (v 1) i →
        ∃ e : ↥(plane (n i)) ≃ₜ Metric.ball (p.z i) (p.radius i),
        ∀ z, (e z).val = p.screen (p.M.mulVec (Poles.endVec x z.val))) ∧
      ∀ D : ℕ → Set J, (∀ l, (D l).Finite) → (∀ k, ∀ᶠ l in atTop, k ∈ D l) →
      ∀ᶠ l in atTop,
        let O := p.outer t hn (D l)
        (∃ γ : Path (p.z (v 2)) (p.z (v 3)), p.Viewed t O o (v 2) (v 3) γ) ∧
        ∀ γ : Path (p.z (v 2)) (p.z (v 3)), p.Viewed t O o (v 2) (v 3) γ →
          (∀ u, γ u ≠ 0) ∧ variation γ = δ := by
  intro v p x hx o
  exact ⟨fun y => by simpa [o] using p.original_view hn x ((p.alignment hn).symm y),
    fun _ hi => p.original_chart hn hx hi,h p _ (p.alignment_inside hn hx)⟩

end CFMPA.Descent.Marking.MetricTarget
