import Lean_Code.Foundations.Descent.AngleLiftMarked
import Lean_Code.Foundations.Descent.FillHoles
import Lean_Code.Foundations.Descent.MixedApply

noncomputable section
namespace CFMP7.Assembly.Backcheck
open Spec Descent.Rigidity Descent.Rigidity.WallStep

variable {Index : Type} {region : Set H} {normal : Index → V4}

private theorem incident_iff (walls : Walls region normal) (normals : WallNormals normal)
    {first last : Index} (distinct : first ≠ last) :
    lorentz (normal first) (normal last) = -1 ↔
      ∃ point : ideal region, lorentz (light point.val) (normal first) = 0 ∧
        lorentz (light point.val) (normal last) = 0 := by
  let ray := normal first + normal last
  have square : lorentz ray ray = 2 + 2 * lorentz (normal first) (normal last) := by
    unfold ray
    rw [lorentz_add,lorentz_swap (normal first) _,lorentz_swap (normal last) _,
      lorentz_add,lorentz_add,walls.unit,walls.unit,lorentz_swap (normal last) (normal first)]
    ring
  constructor
  · intro tangent
    have future : 0 < ray 0 := (normals.2 first last distinct).2
    obtain ⟨unit,form⟩ := direction_unit (v := ray) (by linarith)
      (fun zero => future.ne' (congrFun zero 0))
    have scale (index : Index) :
        ray 0 * lorentz (light (direction ray)) (normal index) =
          lorentz (normal first) (normal index) + lorentz (normal last) (normal index) := by
      rw [← lorentz_scale,← form,lorentz_add]
    have left : lorentz (light (direction ray)) (normal first) = 0 := by
      apply (mul_eq_zero.mp (show ray 0 * _ = 0 from ?_)).resolve_left future.ne'
      rw [scale,walls.unit,lorentz_swap (normal last) _,tangent]; norm_num
    have right : lorentz (light (direction ray)) (normal last) = 0 := by
      apply (mul_eq_zero.mp (show ray 0 * _ = 0 from ?_)).resolve_left future.ne'
      rw [scale,walls.unit,tangent]; norm_num
    refine ⟨⟨direction ray,(walls.test unit).mpr ?_⟩,left,right⟩
    intro index
    by_cases same : first = index
    · subst index; exact left.le
    by_cases other : last = index
    · subst index; exact right.le
    apply nonpos_of_mul_nonpos_right _ future
    rw [scale]
    linarith [walls.sep same,walls.sep other]
  · rintro ⟨point,left,right⟩
    apply (walls.sep distinct).eq_or_lt.resolve_right
    intro strict
    obtain ⟨inside,coeff,_,repr,_⟩ := timelike_lift (v := ray) (by linarith)
    have neg := (light_sign inside.property.1 point.property.2).mp inside.property.2
    rw [repr,lorentz_swap,lorentz_scale,lorentz_add,lorentz_swap (normal first) _,
      lorentz_swap (normal last) _,left,right,add_zero,mul_zero] at neg
    exact lt_irrefl _ neg

theorem all_products (walls : Walls region normal) (normals : WallNormals normal)
    (convex : Convex ℝ (klein '' region)) (null : NullAtInfinity region)
    {move : H → H} {bound : ℝ} {perm : Equiv.Perm Index}
    (onto : move '' region = region) (lower : 1 ≤ bound)
    (lips : LipschitzBounds hypDist region move bound)
    (images : ∀ index, move '' plane (normal index) = plane (normal (perm index))) :
    ∀ first last, lorentz (normal (perm first)) (normal (perm last)) =
      lorentz (normal first) (normal last) := by
  obtain ⟨base,inside⟩ := walls.inside
  obtain ⟨extension,extendsMap,circles⟩ := boundary_homeo hyp_distance convex
    (interior_subset inside) onto lower lips
  have marked (index : Index) := circles _ _ (walls.unit index) (walls.unit (perm index))
    (walls.inc index) (images index)
  intro first last
  by_cases same : first = last
  · rw [same,walls.unit,walls.unit]
  have sent := perm.injective.ne same
  have tangent : lorentz (normal first) (normal last) = -1 ↔
      lorentz (normal (perm first)) (normal (perm last)) = -1 := by
    rw [incident_iff walls normals same,incident_iff walls normals sent]
    constructor
    · rintro ⟨point,left,right⟩
      exact ⟨extension point,(marked first point).mp left,(marked last point).mp right⟩
    · rintro ⟨image,left,right⟩
      obtain ⟨point,rfl⟩ := extension.surjective image
      exact ⟨point,(marked first point).mpr left,(marked last point).mpr right⟩
  rcases (walls.sep same).eq_or_lt with touch | gap
  · exact (tangent.mp touch).trans touch.symm
  have movedGap := (walls.sep sent).lt_of_ne (mt tangent.mpr gap.ne)
  let pair : Fin 2 → Index := ![last,first]
  obtain ⟨axis⟩ := walls.axis (p := pair) gap
  obtain ⟨movedAxis⟩ := (walls.relabel perm).axis (p := pair) movedGap
  let src : Chart region normal pair := ⟨axis,walls⟩
  let dst : Chart region (normal ∘ perm) pair := ⟨movedAxis,walls.relabel perm⟩
  let transport : WallStep.Marked src.height dst.height src.center src.rad dst.center dst.rad :=
    ⟨⟨src.carpet null,dst.carpet null,src.null_residue null,dst.null_residue null,
      src.transfer dst extension,src.ends dst (ext := extension) (fun side => marked (pair side)),
      src.control dst hyp_distance convex onto lower lips extendsMap⟩,
      fun index => src.holes dst (ext := extension) (marked index.val),
      fun index point mem => src.circle point index.val ((src.rim point index).mp (Metric.mem_sphere.mp mem))⟩
  obtain ⟨_,continuous,nonzero,agree,_,_⟩ := transport.exists_fill
  obtain ⟨reverse,_,liftCont,lift⟩ := transport.angle_lift continuous nonzero agree
  exact pair_product_of_lift src dst transport reverse liftCont lift transport.horizontal_null
    (transport.vertical_null liftCont lift)

end CFMP7.Assembly.Backcheck
