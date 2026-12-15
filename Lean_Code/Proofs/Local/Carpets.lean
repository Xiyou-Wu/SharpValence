import Lean_Code.Proofs.Local.Visual
import Lean_Code.Foundations.Descent.DeckRigid

/-! R2 §12. Coarse two-domain variant of CFMP7.Descent.WallStepMap.
The marked carpet rigidity theorem gives each individual pair product. -/
noncomputable section
namespace CFMPA.Coarse
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity CFMP7.Descent.Rigidity.WallStep
open Real Set Metric Filter Topology MeasureTheory
variable {K T : Set H} {f g : H → H} {N : ℕ}
variable {I J : Type} {n : I → V4} {p : Fin 2 → I} {m : J → V4} {q : Fin 2 → J}
    (src : Chart K n p) (dst : Chart T m q)

def transfer (ext : ideal K ≃ₜ ideal T) : src.trace ≃ₜ dst.trace :=
  (src.homeo.trans ext).trans dst.homeo.symm

theorem conjugate (ext : ideal K ≃ₜ ideal T) (z : src.trace) :
    dst.homeo (transfer src dst ext z) = ext (src.homeo z) := by simp [transfer]

theorem sky_transfer (ext : ideal K ≃ₜ ideal T) (z : src.trace) :
    dst.sky (transfer src dst ext z).val = (ext (src.homeo z)).val :=
  congrArg Subtype.val (conjugate src dst ext z)

theorem marks {ext : ideal K ≃ₜ ideal T} {i : I} {j : J}
    (mark : ∀ w : ideal K, lorentz (light w.val) (n i) = 0 ↔ lorentz (light (ext w).val) (m j) = 0)
    (z : src.trace) : lorentz (light (src.sky z.val)) (n i) = 0 ↔
      lorentz (light (dst.sky (transfer src dst ext z).val)) (m j) = 0 := by
  rw [sky_transfer src dst]
  exact mark (src.homeo z)

theorem ends {ext : ideal K ≃ₜ ideal T} (mark : ∀ i, ∀ w : ideal K,
    lorentz (light w.val) (n (p i)) = 0 ↔ lorentz (light (ext w).val) (m (q i)) = 0)
    (z : src.trace) : (‖z.val‖ = 1 ↔ ‖(transfer src dst ext z).val‖ = 1) ∧
      (‖z.val‖ = exp src.height ↔ ‖(transfer src dst ext z).val‖ = exp dst.height) := by
  rw [src.inner,dst.inner,src.outer,dst.outer]
  exact ⟨marks src dst (mark 0) z,marks src dst (mark 1) z⟩

theorem holes {ext : ideal K ≃ₜ ideal T} {i : Other p} {j : Other q}
    (mark : ∀ w : ideal K, lorentz (light w.val) (n i.val) = 0 ↔
      lorentz (light (ext w).val) (m j.val) = 0) (z : src.trace) :
    z.val ∈ sphere (src.center i) (src.rad i) ↔
      (transfer src dst ext z).val ∈ sphere (dst.center j) (dst.rad j) := by
  rw [mem_sphere,mem_sphere,src.rim,dst.rim]
  exact marks src dst mark z

theorem control (b : Bridge K T f g N) {ext : ideal K ≃ₜ ideal T}
    (he : Extends K T f ext) : Controlled (transfer src dst ext) := by
  intro factor pos
  obtain ⟨lo,plo,hlo⟩ := src.comparable
  obtain ⟨hi,phi,hhi⟩ := dst.comparable
  obtain ⟨base,inside⟩ := src.walls.inside
  let bound := lo * (factor^2 + (1+factor)^2)
  have pb : 0 < bound := by unfold bound; positivity
  obtain ⟨constant,cp,vc⟩ := visual_control b (interior_subset inside) he
    (bound*lo + 1) (by positivity)
  let move := transfer src dst ext
  refine ⟨√(hi * constant * hi),by positivity,?_⟩
  intro x y z hxy
  by_cases zero : dist x.val z.val = 0
  · rw [zero,mul_zero] at hxy
    have eq : x = y := Subtype.ext (dist_eq_zero.mp (le_antisymm hxy dist_nonneg))
    rw [eq,dist_self]; positivity
  have pxz : 0 < dist x.val z.val := lt_of_le_of_ne dist_nonneg (Ne.symm zero)
  have hzy : dist z.val y.val ≤ (1+factor)*dist x.val z.val := by
    linarith [dist_triangle z.val x.val y.val,dist_comm z.val x.val]
  have estimate : chordSq (src.homeo x).val (src.homeo y).val +
      chordSq (src.homeo z).val (src.homeo y).val ≤ bound * dist x.val z.val ^ 2 := by
    refine (add_le_add (hlo x y).1 (hlo z y).1).trans ?_
    calc
      _ ≤ lo * (factor * dist x.val z.val)^2 + lo * ((1+factor) * dist x.val z.val)^2 := by gcongr
      _ = _ := by unfold bound; ring
  have last := (hlo x z).2
  have gap := pos_of_mul_pos_right ((sq_pos_of_pos pxz).trans_le last) plo.le
  have d1 := vc (src.homeo x) (src.homeo y) (src.homeo z)
    (estimate.trans_lt (by linarith only [gap,mul_le_mul_of_nonneg_left last pb.le]))
  rw [← conjugate src dst ext,← conjugate src dst ext,← conjugate src dst ext] at d1
  have d2 := (hhi (move x) (move y)).2.trans (mul_le_mul_of_nonneg_left
    (d1.trans (mul_le_mul_of_nonneg_left (hhi (move x) (move z)).1 cp.le)) phi.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact d2.trans_eq (by simp only [move,mul_assoc])

theorem pair (b : Bridge K T f g N) {m : I → V4} (src : Chart K n p) (dst : Chart T m p)
    (null : NullAtInfinity K) (null' : NullAtInfinity T)
    (planes : ∀ i, f '' plane (n i) = plane (m i)) :
    lorentz (m (p 1)) (m (p 0)) = lorentz (n (p 1)) (n (p 0)) := by
  obtain ⟨base,inside⟩ := src.walls.inside
  obtain ⟨ext,he,mark⟩ := homeo b (interior_subset inside)
  have link (i : I) := mark _ _ (src.walls.unit i) (dst.walls.unit i)
    (src.walls.inc i) (planes i)
  let tr : Marked src.height dst.height src.center src.rad dst.center dst.rad :=
    ⟨⟨src.carpet null,dst.carpet null',src.null_residue null,dst.null_residue null',
      transfer src dst ext,ends src dst (fun i => link (p i)),control src dst b he⟩,
      fun i => holes src dst (link i.val),
      fun i z hz => src.circle z i.val ((src.rim z i).mp (Metric.mem_sphere.mp hz))⟩
  have eq := dst.product
  rw [tr.height_eq,src.product,neg_inj] at eq
  exact eq.symm

theorem products (b : Bridge K T f g N) {m : I → V4} (s : Walls K n) (t : Walls T m)
    (null : NullAtInfinity K) (null' : NullAtInfinity T)
    (planes : ∀ i, f '' plane (n i) = plane (m i))
    (sep : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1)
    (sep' : ∀ i j, i ≠ j → lorentz (m i) (m j) < -1)
    (i j : I) : lorentz (m i) (m j) = lorentz (n i) (n j) := by
  by_cases ne : i = j
  · rw [ne,s.unit,t.unit]
  let p : Fin 2 → I := ![j,i]
  obtain ⟨a⟩ := s.axis (p := p) (sep i j ne)
  obtain ⟨c⟩ := t.axis (p := p) (sep' i j ne)
  exact pair b (p := p) ⟨a,s⟩ ⟨c,t⟩ null null' planes

end CFMPA.Coarse
