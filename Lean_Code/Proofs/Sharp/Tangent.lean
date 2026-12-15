import Lean_Code.Proofs.Sharp.Propagate
import Lean_Code.Proofs.Volume.TangentRay

/-! R2 Lemma 7.2. The signed angle identity from actual oriented tangent
rays of the semicircle and vertical edges. Adjacent rays are transported
to the same chart by direct linear isometries of the metric tensors. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped unitInterval Classical
variable {F : Type}

def inward (t : F → Triangle) (η : F → ℝ) (j : Dart F) :=
  if η j.1 = 1 then (t j.1).firstRay j.2 else (t j.1).lastRay j.2

def outward (t : F → Triangle) (η : F → ℝ) (j : Dart F) :=
  if η j.1 = 1 then (t j.1).lastRay j.2 else (t j.1).firstRay j.2

structure TangentAtlas (t : F → Triangle) (next : Equiv.Perm (Dart F)) (η : F → ℝ) where
  map : Dart F → Plane →L[ℝ] Plane
  metric : ∀ j, ∃ x y : Plane, 0 < x.2 ∧ 0 < y.2 ∧
    ∀ u v, metricAt y (map j u) (map j v) = metricAt x u v
  direct : ∀ j, 0 < (map j).det
  shared : ∀ j, ∃ r : ℝ, 0 < r ∧
    map j (outward t η j) = r • map (next j) (inward t η (next j))

theorem tangent_turn (t : F → Triangle) (next : Equiv.Perm (Dart F)) (η : F → ℝ)
    (hs : ∀ i, η i = 1 ∨ η i = -1) (a : TangentAtlas t next η) (j : Dart F) :
    ((η j.1 * (t j.1).angle j.2 : ℝ) : Angle) =
      direction (a.map (next j) (inward t η (next j))) -
      direction (a.map j (inward t η j)) := by
  obtain ⟨x,y,hx,hy,he⟩ := a.metric j
  obtain ⟨r,hr,hg⟩ := a.shared j
  have H (z : Plane) : direction (r • z) = direction z := by
    have H' : asComplex (r • z) = (r : ℂ) * asComplex z := by
      apply Complex.ext <;> simp [asComplex]
    rw [direction,direction,H',Complex.arg_real_mul _ hr]
  have hi : inward t η j ≠ 0 := by
    unfold inward
    split
    · exact (t _).firstRay_ne _
    exact (t _).lastRay_ne _
  have ho : outward t η j ≠ 0 := by
    unfold outward
    split
    · exact (t _).lastRay_ne _
    exact (t _).firstRay_ne _
  rw [← H (a.map (next j) _),← hg,direct_angle hx hy _ he (a.direct j) hi ho]
  rcases hs j.1 with h|h
  · simpa only [inward,outward,h,if_true,one_mul] using (t j.1).direction j.2
  simp only [inward,outward,h,neg_one_mul,Angle.coe_neg,(t j.1).direction,neg_sub]
  norm_num

end CFMPA.Sharp
