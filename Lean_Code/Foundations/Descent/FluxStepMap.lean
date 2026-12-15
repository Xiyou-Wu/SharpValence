import Lean_Code.Foundations.Descent.FluxStepLines
import Lean_Code.Foundations.Descent.PlanePairs

namespace CFMP7.Descent.LogDisk
open Real Set Metric MeasureTheory
noncomputable section

def mixedH (E : Set ℂ) (u : ℂ → ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioc 0 (2*π) ∧ ∃ x, site x p.1 ∈ E ∧ u (site x p.1) = p.2}

def mixedV (E : Set ℂ) (v : ℂ → ℝ) :=
  (fun z => (-log ‖z‖, v z)) '' E

def radial (f : ℂ → ℂ) (z : ℂ) := log ‖f z‖ - log ‖z‖

variable {I : Type} {L M : ℝ} {c d : I → ℂ} {r s : I → ℝ} {u v : ℂ → ℝ}

theorem Carpet.horizontal (hc : Carpet L c r) (hu : ContinuousOn u (residual L c r))
    (ends : ∀ y, u (site L y) - u (site 0 y) = M-L) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)), LineTrace (fun i => jumpH (c i) (ratio c r i) u t)
      (M-L) {y | (t,y) ∈ mixedH (residual L c r) u} := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine hc.trace (P := fun x => site x t) hc.pos.le (site_cont continuous_id continuous_const)
    ?_ hu (ends t) (fun x hx => ⟨ht,x,hx,rfl⟩) (hc.sectionH u t)
  intro x hx
  rw [site_norm]
  exact ⟨one_le_exp_iff.mpr hx.1,exp_le_exp.mpr hx.2⟩

theorem Carpet.vertical (hc : Carpet L c r) (hv : ContinuousOn v (residual L c r)) :
    ∀ᵐ t ∂volume.restrict (Ioc (-L) 0), LineTrace (fun i => jumpV (c i) (ratio c r i) v t)
      0 {y | (t,y) ∈ mixedV (residual L c r) v} := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨m,hm⟩ := hc.seam t
  refine hc.trace (P := site (-t)) (show m ≤ m+2*π by linarith [pi_pos])
    (site_cont continuous_const continuous_id) ?_ hv ?_ ?_ (hc.sectionV v t m hm)
  · intro x _
    rw [site_norm]
    exact ⟨one_le_exp_iff.mpr (neg_nonneg.mpr ht.2),exp_le_exp.mpr (by linarith [ht.1])⟩
  · rw [site_period,sub_self]
  intro x hx
  exact ⟨_,hx,by simp [site_norm]⟩

theorem Carpet.countable_index (hc : Carpet L c r) : Countable I :=
  Pairwise.countable_of_isOpen_disjoint (s := fun i => ball (c i) (r i)) hc.apart
    (fun _ => isOpen_ball) (fun i => ⟨_,mem_ball_self (hc.radii i)⟩)

theorem Carpet.ends_mem (hc : Carpet L c r) (y : ℝ) :
    site 0 y ∈ residual L c r ∧ site L y ∈ residual L c r := by
  have lo : ‖site 0 y‖ = 1 := by rw [site_norm,exp_zero]
  have hi := site_norm L y
  have hL := one_le_exp_iff.mpr hc.pos.le
  exact ⟨⟨lo.ge,lo.le.trans hL,fun i => le_of_not_gt fun h => lo.not_gt (hc.inside i h).1⟩,
    ⟨hL.trans hi.ge,hi.le,fun i => le_of_not_gt fun h => hi.not_lt (hc.inside i h).2⟩⟩

theorem Carpet.rigid_shift (hc : Carpet L c r) (hd : Carpet M d s)
    (hu : ContinuousOn u (residual L c r)) (hv : ContinuousOn v (residual L c r))
    (ends : ∀ y, u (site L y) - u (site 0 y) = M-L)
    (map : ∀ i x y, site x y ∈ sphere (c i) (r i) → shift u v x y ∈ sphere (d i) (s i))
    (hh : volume (mixedH (residual L c r) u) = 0)
    (vh : volume (mixedV (residual L c r) v) = 0) : M = L := by
  letI := hc.countable_index
  have im := hc.boundary_image hd (centers := d) (fun _ => rfl) hu hv map
  exact hc.rigid hd im (hc.flux_sum hd im hh vh (hc.horizontal hu ends) (hc.vertical hv))

def orient (rev : Bool) (z : ℂ) := if rev then Complex.conjLIE z else z

theorem norm_orient (rev : Bool) (z : ℂ) : ‖orient rev z‖ = ‖z‖ := by
  unfold orient
  split
  · exact Complex.conjLIE.norm_map _
  rfl

theorem dist_orient (rev : Bool) (z w : ℂ) : dist (orient rev z) (orient rev w) = dist z w := by
  cases rev
  · rfl
  exact Complex.isometry_conj.dist_eq _ _

theorem Carpet.flux_of_lift (hc : Carpet L c r) (hd : Carpet M d s) {f : ℂ → ℂ}
    (hf : ContinuousOn f (residual L c r))
    (image : MapsTo f (residual L c r) (residual M d s))
    (ends : ∀ z ∈ residual L c r, (‖z‖ = 1 → ‖f z‖ = 1) ∧ (‖z‖ = exp L → ‖f z‖ = exp M))
    (holes : ∀ i, MapsTo f (sphere (c i) (r i)) (sphere (d i) (s i)))
    (rev : Bool) (hv : ContinuousOn v (residual L c r))
    (lift : ∀ x y, site x y ∈ residual L c r →
      site (log ‖f (site x y)‖) (y + v (site x y)) = orient rev (f (site x y)))
    (hh : volume (mixedH (residual L c r) (radial f)) = 0)
    (vh : volume (mixedV (residual L c r) v) = 0) :
    ∃ U V : I → ℝ → ℝ, (∀ i, Image (ratio c r i) (ratio d s i) (U i) (V i)) ∧
      HasSum (fun i => flux (ratio c r i) (U i) (V i)) (2*π*(M-L)) := by
  letI := hc.countable_index
  have hu : ContinuousOn (radial f) (residual L c r) :=
    (hf.norm.log (fun z hz => (zero_lt_one.trans_le (image hz).1).ne')).sub
      (continuous_norm.continuousOn.log (fun z hz => (zero_lt_one.trans_le hz.1).ne'))
  have heq (y : ℝ) : radial f (site L y) - radial f (site 0 y) = M-L := by
    obtain ⟨hl,hr⟩ := hc.ends_mem y
    have he := (ends _ hl).1 (by rw [site_norm,exp_zero])
    have he' := (ends _ hr).2 (site_norm _ _)
    simp [radial,he,he',site_norm]
  have hmap (i : I) (x y : ℝ) (hm : site x y ∈ sphere (c i) (r i)) :
      shift (radial f) v x y ∈ sphere (orient rev (d i)) (s i) := by
    rw [shift,radial,site_norm,log_exp,add_sub_cancel,lift _ _ (hc.sphere_mem hm),mem_sphere,
      dist_orient]
    exact mem_sphere.mp (holes i hm)
  have im := hc.boundary_image hd (centers := fun i => orient rev (d i))
    (fun _ => norm_orient _ _) hu hv hmap
  exact ⟨_,_,im,hc.flux_sum hd im hh vh (hc.horizontal hu heq) (hc.vertical hv)⟩

open scoped Classical in
def ambient {E F : Set ℂ} (move : E ≃ₜ F) (z : ℂ) :=
  if hz : z ∈ E then (move ⟨z,hz⟩).val else 0

theorem ambient_eq {E F : Set ℂ} (move : E ≃ₜ F) {z : ℂ} (hz : z ∈ E) :
    ambient move z = (move ⟨z,hz⟩).val := by rw [ambient,dif_pos hz]

theorem Carpet.rigid_homeo (hc : Carpet L c r) (hd : Carpet M d s)
    (move : residual L c r ≃ₜ residual M d s)
    (ends : ∀ z, (‖z.val‖ = 1 ↔ ‖(move z).val‖ = 1) ∧ (‖z.val‖ = exp L ↔ ‖(move z).val‖ = exp M))
    (holes : ∀ i z, z.val ∈ sphere (c i) (r i) ↔ (move z).val ∈ sphere (d i) (s i))
    (rev : Bool) (hv : ContinuousOn v (residual L c r))
    (lift : ∀ x y (hz : site x y ∈ residual L c r),
      site (log ‖(move ⟨site x y,hz⟩).val‖) (y + v (site x y)) = orient rev (move ⟨site x y,hz⟩).val)
    (hh : volume (mixedH (residual L c r) (radial (ambient move))) = 0)
    (vh : volume (mixedV (residual L c r) v) = 0) : M = L := by
  letI := hc.countable_index
  suffices h : ∃ U V : I → ℝ → ℝ, (∀ i, Image (ratio c r i) (ratio d s i) (U i) (V i)) ∧
      HasSum (fun i => flux (ratio c r i) (U i) (V i)) (2*π*(M-L)) by
    obtain ⟨_,_,im,total⟩ := h
    exact hc.rigid hd im total
  refine hc.flux_of_lift hd (f := ambient move) ?_ ?_ ?_ ?_ rev hv ?_ hh vh
  · rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp move.continuous).congr fun z => (ambient_eq move z.property).symm
  · intro z hz
    rw [ambient_eq move hz]
    exact (move ⟨z,hz⟩).property
  · intro z hz
    rw [ambient_eq move hz]
    exact ⟨(ends ⟨z,hz⟩).1.mp,(ends ⟨z,hz⟩).2.mp⟩
  · intro i z hz
    rw [ambient_eq move (hc.sphere_mem hz)]
    exact (holes i ⟨z,hc.sphere_mem hz⟩).mp hz
  intro x y hz
  rw [ambient_eq move hz]
  exact lift x y hz

open CFMP7.Spec

theorem Carpet.pair_product {n m : Fin 2 → V4}
    (hc : Carpet L c r) (hd : Carpet M d s) (src : cosh L = -lorentz (n 1) (n 0))
    (dst : cosh M = -lorentz (m 1) (m 0)) (move : residual L c r ≃ₜ residual M d s)
    (ends : ∀ z, (‖z.val‖ = 1 ↔ ‖(move z).val‖ = 1) ∧ (‖z.val‖ = exp L ↔ ‖(move z).val‖ = exp M))
    (holes : ∀ i z, z.val ∈ sphere (c i) (r i) ↔ (move z).val ∈ sphere (d i) (s i))
    (rev : Bool) (hv : ContinuousOn v (residual L c r))
    (lift : ∀ x y (hz : site x y ∈ residual L c r),
      site (log ‖(move ⟨site x y,hz⟩).val‖) (y + v (site x y)) = orient rev (move ⟨site x y,hz⟩).val)
    (hh : volume (mixedH (residual L c r) (radial (ambient move))) = 0)
    (vh : volume (mixedV (residual L c r) v) = 0) :
    lorentz (m 1) (m 0) = lorentz (n 1) (n 0) := by
  rw [hc.rigid_homeo hd move ends holes rev hv lift hh vh,src,neg_inj] at dst
  exact dst.symm

end
end CFMP7.Descent.LogDisk
