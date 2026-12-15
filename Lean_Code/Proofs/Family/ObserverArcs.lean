import Lean_Code.Proofs.Family.ObserverCoordinate

/-! Any drawn arc in an off-axis truncation disk and its straight
center completion give admissible end pieces in the turn computation. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.IdealDisk Set
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {a b c d : W} (p : Poles n a b)
    {o : CFMP7.Descent.Rigidity.H}

def diskChart (hn : WallNormals n) (hc : Off a b c) :
    ↥(CFMPA.Descent.IdealDisk.disk (p.vec c)) ≃ₜ Metric.ball (p.z c) (p.radius c) :=
  let e : ↥(CFMPA.Descent.IdealDisk.disk (p.vec c)) ≃ₜ
      {u : finiteSky // u.val ∈ CFMPA.Descent.IdealDisk.disk (p.vec c)} :=
    { toFun := fun u => ⟨⟨u.val,u.property.1,(omitted _ u.property.1).mpr (by
        intro h; exact hc.2 ((p.pole_infty hn c).mp (h ▸ u.property)))⟩,u.property⟩
      invFun := fun u => ⟨u.val.val,u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  e.trans ((p.coordinate.image _).trans (Homeomorph.setCongr ((p.coordinate_disks hn).2.2 c hc)))

def wallChart (hn : WallNormals n) (hc : Off a b c) (ho : p.Inside o) :
    ↥(plane (p.vec c)) ≃ₜ Metric.ball (p.z c) (p.radius c) :=
  (radial (ho c)).trans (p.diskChart hn hc)

theorem wallChart_apply (hn : WallNormals n) (hc : Off a b c) (ho : p.Inside o)
    (x : ↥(plane (p.vec c))) : (p.wallChart hn hc ho x).val = p.view o x.val :=
  (p.null_direction (end_null _ _) (end_future (show x.val ≠ o by
    intro e; exact (ho _).ne (e ▸ x.property)))).symm

theorem ball_re (hn : WallNormals n) (hc : Off a b c) {w : ℂ}
    (hw : w ∈ Metric.ball (p.z c) (p.radius c)) : 0 < (w / p.z c).re := by
  rw [← p.wall_disk_image hn hc (p.mid_inside hn)] at hw
  obtain ⟨x,hx,rfl⟩ := hw
  exact p.wall_re hn hc (p.mid_inside hn) hx

theorem complete_in_disk (hn : WallNormals n) {x y : ℂ} (γ : Path x y)
    (h : ∀ i, γ i ∈ Metric.ball (p.z c) (p.radius c)) :
    ∀ i, ((chord (p.z c) x).trans γ) i ∈ Metric.ball (p.z c) (p.radius c) := by
  have hx : x ∈ Metric.ball (p.z c) (p.radius c) := by simpa using h 0
  have e (s : I) : chord (p.z c) x s ∈ Metric.ball (p.z c) (p.radius c) := by
    have H := convex_ball (p.z c) (p.radius c) (Metric.mem_ball_self (p.radius_pos hn _)) hx
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)
    rw [Complex.real_smul,Complex.real_smul] at H
    exact H
  intro i
  rw [Path.trans_apply]
  split
  · exact e _
  exact h _

theorem project_arc (hn : WallNormals n) (hc : Off a b c) (ho : p.Inside o)
    {x y : CFMP7.Descent.Rigidity.H} (γ : Path x y) (h : ∀ i, γ i ∈ plane (p.vec c)) :
    ∃ η : Path (p.view o x) (p.view o y), (∀ i, η i = p.view o (γ i)) ∧
      (∀ i, ((chord (p.z c) (p.view o x)).trans η) i ∈ Metric.ball (p.z c) (p.radius c)) := by
  have hc' : Continuous (fun i => p.view o (γ i)) := by
    let u : I → ↥(plane (p.vec c)) := fun i => ⟨γ i,h i⟩
    have hu : Continuous u := γ.continuous.subtype_mk _
    have eq (i) : p.view o (γ i) = (p.wallChart hn hc ho (u i)).val :=
      (p.wallChart_apply hn hc ho (u i)).symm
    simp_rw [eq]
    exact ((p.wallChart hn hc ho).continuous.comp hu).subtype_val
  let η : Path (p.view o x) (p.view o y) := ⟨⟨_,hc'⟩,by simp,by simp⟩
  exact ⟨η,fun _ => rfl,p.complete_in_disk hn _ (fun i => p.wall_disk hn hc ho (h i))⟩

theorem projected_leaf {t : J → Tile n} (hn : WallNormals n)
    {outside : Set CFMP7.Descent.Rigidity.H} {e : I → CFMP7.Descent.Rigidity.H}
    (f : FaceAt t a b c d d) (he : p.Trim outside c d e)
    {x u v y : ℂ} {l : Path x u} {m : Path u v} {r : Path v y}
    (hl : ∀ i, l i ∈ Metric.ball (p.z c) (p.radius c))
    (hm : ∀ i, m i = p.view o (e i))
    (hr : ∀ i, r i ∈ Metric.ball (p.z d) (p.radius d)) :
    p.Viewed t outside o c d ((l.trans m).trans r) :=
  Viewed.start f he (fun i => p.ball_re hn f.1 (hl i)) hm (fun i => p.ball_re hn f.2.1 (hr i))

end CFMPA.Quant.Axis.Poles
