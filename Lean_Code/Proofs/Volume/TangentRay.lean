import Lean_Code.Proofs.Volume.AreaAngle

/-! R2 Lemma 7.2. Unit tangent directions of the two incident geodesic
segments. At the middle vertex the two segments go to opposite sides. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Arc

def ray (θ : ℝ) : XY := (cos θ,sin θ)

theorem ray_ne (θ : ℝ) : ray θ ≠ 0 := by
  intro h
  have hc : cos θ = 0 := congrArg Prod.fst h
  have hs : sin θ = 0 := congrArg Prod.snd h
  have := sin_sq_add_cos_sq θ
  rw [hc,hs] at this
  norm_num at this

theorem ray_direction (θ : ℝ) : direction (ray θ) = (θ : Angle) := by
  have he : asComplex (ray θ) =
      Angle.cos (θ : Angle) + Angle.sin (θ : Angle) * Complex.I := by
    apply Complex.ext <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin,asComplex,ray]
  rw [direction,he,Complex.arg_cos_add_sin_mul_I_coe_angle]

theorem ray_tangent (g : Arc) {x : ℝ} (h : 0 < g.height x) :
    HasDerivAt g.height ((ray (g.incl x)).2 / (ray (g.incl x)).1) x := by
  simpa only [ray,tan_eq_sin_div_cos] using g.tangent h

namespace Triangle

def parallelRays (a b d : ℝ) : ℝ × ℝ := (min a b + d,max a b + d)
def oppositeRays (a b : ℝ) : ℝ × ℝ :=
  if a ≤ b then (b,a+π) else (a-π,b)

theorem parallel_gap (a b d : ℝ) :
    (parallelRays a b d).2 - (parallelRays a b d).1 = |a-b| := by
  rcases le_total a b with h|h
  · simp only [parallelRays,min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  simp only [parallelRays,min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem opposite_gap (a b : ℝ) :
    (oppositeRays a b).2 - (oppositeRays a b).1 = π - |b-a| := by
  by_cases h : a ≤ b
  · simp only [oppositeRays,if_pos h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp only [oppositeRays,if_neg h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
  ring

def sector : Triangle → Fin 3 → ℝ × ℝ
  | .left A B C _ _ _ =>
      ![((A.link C).incl A.x,π/2),(-π/2,(B.link C).incl A.x),
        parallelRays ((A.link C).incl C.x) ((B.link C).incl C.x) π]
  | .right A B C _ _ _ =>
      ![parallelRays ((A.link C).incl A.x) ((A.link B).incl A.x) 0,
        (π/2,(A.link B).incl B.x+π),((A.link C).incl B.x+π,3*π/2)]
  | .proper A B C _ _ _ =>
      ![parallelRays ((A.link C).incl A.x) ((A.link B).incl A.x) 0,
        oppositeRays ((A.link B).incl B.x) ((B.link C).incl B.x),
        parallelRays ((B.link C).incl C.x) ((A.link C).incl C.x) π]

def firstRay (t : Triangle) (i : Fin 3) := ray (t.sector i).1
def lastRay (t : Triangle) (i : Fin 3) := ray (t.sector i).2

theorem firstRay_ne (t : Triangle) (i) : t.firstRay i ≠ 0 := ray_ne _
theorem lastRay_ne (t : Triangle) (i) : t.lastRay i ≠ 0 := ray_ne _

theorem sector_gap (t : Triangle) (i) : (t.sector i).2 - (t.sector i).1 = t.angle i := by
  cases t <;> fin_cases i <;> simp [angle,angles,sector,parallel_gap,opposite_gap] <;> ring

theorem direction (t : Triangle) (i) :
    (t.angle i : Angle) = HalfPlane.direction (t.lastRay i) - HalfPlane.direction (t.firstRay i) := by
  rw [firstRay,lastRay,ray_direction,ray_direction,← Angle.coe_sub,t.sector_gap]

end Triangle
end CFMPA.HalfPlane

