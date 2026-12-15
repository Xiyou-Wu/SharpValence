import Lean_Code.Proofs.Local.Twins
import Lean_Code.Proofs.Sharp.Develop
import Lean_Code.Foundations.Descent.WallGeodesic

/-! R2 §3. Convert the hyperboloid coordinates into charts for the
actual hyperbolic distance. The reflected balls intersect on an equator.
Every path distance between the two halves can be realized via this equator. -/
noncomputable section
namespace CFMPA.Development.Twins
open CFMP7.Spec CFMP7.Descent.Rigidity Metric Set Real

def centre : Model := ⟨⟨![1,0,0,0],by change -(1 * 1 : ℝ) + 0*0 + 0*0 + 0*0 = -1 ∧ (0:ℝ) < 1;norm_num⟩⟩
def axis (x : Model) : ℝ := x.pt.val 3

theorem metric_cosh (x y : Model) : cosh (dist x y) = -lorentz x.pt.val y.pt.val :=
  (hyp_distance x.pt y.pt).2

theorem radial (x : Model) : cosh (dist x centre) = x.pt.val 0 := by
  rw [metric_cosh]; simp [centre,lorentz]

theorem model_ext {x y : Model} (h : x.pt.val = y.pt.val) : x = y := by
  exact congrArg identifyH (Subtype.ext h)

def flip (x : Model) : Model :=
  ⟨⟨![x.pt.val 0,x.pt.val 1,x.pt.val 2,-x.pt.val 3],by
    exact ⟨by simpa [lorentz] using x.pt.property.1,x.pt.property.2⟩⟩⟩

theorem flip_axis (x : Model) : axis (flip x) = -axis x := rfl

theorem flip_fixed {x : Model} (h : axis x = 0) : flip x = x := by
  apply model_ext
  funext i
  fin_cases i <;> first | rfl | exact show -axis x = axis x by rw [h,neg_zero]

theorem flip_flip (x : Model) : flip (flip x) = x := by
  apply model_ext
  funext i
  fin_cases i <;> first | rfl | exact neg_neg _

theorem flip_iso (x y : Model) : dist (flip x) (flip y) = dist x y := by
  have hh : cosh (dist (flip x) (flip y)) = cosh (dist x y) := by
    rw [metric_cosh,metric_cosh];simp [flip,lorentz]
  exact le_antisymm (not_lt.mp fun hl =>
    hh.symm.not_lt ((CFMP7.Descent.cosh_lt dist_nonneg dist_nonneg).mpr hl))
    (not_lt.mp fun hl => hh.not_lt ((CFMP7.Descent.cosh_lt dist_nonneg dist_nonneg).mpr hl))

theorem flip_ball {x : Model} {r : ℝ} (h : x ∈ ball centre r) : flip x ∈ ball centre r := by
  rw [mem_ball,← flip_fixed (x:=centre) rfl,flip_iso]
  exact h

theorem equator {x y : Model} (hx : 0 ≤ axis x) (hy : axis y ≤ 0) :
    ∃ z, axis z = 0 ∧ dist x z + dist y z = dist x y := by
  by_cases e : x.pt = y.pt
  · have he : x = y := congrArg identifyH e
    subst y
    exact ⟨x,le_antisymm hy hx,by simp⟩
  let n : Empty → V4 := Empty.elim
  obtain ⟨γ,h0,h1,_,hd⟩ := wall_geodesic (n:=n)
    (show x.pt ∈ wallRegion n from fun i => i.elim)
    (show y.pt ∈ wallRegion n from fun i => i.elim) e
  have hi : Isometry (identifyH ∘ γ) := isometry_iff_dist_eq.mpr
    fun t s => (hd t s).trans (Real.dist_eq _ _).symm
  have hc : Continuous (fun t => (γ t).val 3) :=
    (continuous_apply _).comp (continuous_subtype_val.comp (model_inverse.comp hi.continuous))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (hyp_distance x.pt y.pt).1 hc.continuousOn
    (show (0:ℝ) ∈ Icc ((γ (hypDist x.pt y.pt)).val 3) ((γ 0).val 3) by rw [h0,h1];exact ⟨hy,hx⟩)
  refine ⟨identifyH (γ t),he,?_⟩
  have ha := hd 0 t
  have hb := hd (hypDist x.pt y.pt) t
  rw [h0,zero_sub,abs_neg,abs_of_nonneg ht.1] at ha
  rw [h1,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hb
  exact (congrArg₂ (· + ·) ha hb).trans (add_sub_cancel _ _)

variable {Y : Type} [MetricSpace Y]

def source (c : Prop) (r : ℝ) : Set Model := {u ∈ ball centre r | c → 0 ≤ axis u}

structure Patch (bd : Set Y) (y : Y) where
  r : ℝ
  pos : 0 < r
  q : Model → Y
  atCentre : q centre = y
  onto : SurjOn q (source (y ∈ bd) r) (ball y r)
  metric : ∀ u ∈ source (y ∈ bd) r, ∀ v ∈ source (y ∈ bd) r, dist (q u) (q v) = dist u v
  rim : ∀ u ∈ source (y ∈ bd) r, q u ∈ bd ↔ y ∈ bd ∧ axis u = 0

theorem patch {bd : Set Y} {y : Y} (h : LocalChart bd y) : Nonempty (Patch bd y) := by
  obtain ⟨r,φ,hr,h0,hb,hm,hd⟩ := h
  letI : Nonempty Y := ⟨y⟩
  let q := Function.invFunOn φ (ball y r)
  let f (u : Model) := q u.pt.val
  have H (u : Model) : u ∈ source (y ∈ bd) r ↔ u.pt.val ∈ modelBall (y ∈ bd) r := by
    simp only [source,mem_setOf_eq,mem_ball,← CFMP7.Descent.cosh_lt dist_nonneg hr.le,
      radial,modelBall,u.pt.property.1,u.pt.property.2,true_and,axis]
  have hq {u : Model} (hu : u ∈ source (y ∈ bd) r) : f u ∈ ball y r :=
    hb.surjOn.mapsTo_invFunOn ((H u).mp hu)
  have he {u : Model} (hu : u ∈ source (y ∈ bd) r) : φ (f u) = u.pt.val :=
    hb.surjOn.rightInvOn_invFunOn ((H u).mp hu)
  refine ⟨r,hr,f,?_,?_,?_,?_⟩
  · exact (congrArg q h0.symm).trans (hb.invOn_invFunOn.1 (mem_ball_self hr))
  · intro z hz
    let u : Model := ⟨⟨φ z,(hb.mapsTo hz).1,(hb.mapsTo hz).2.1⟩⟩
    exact ⟨u,(H u).mpr (hb.mapsTo hz),hb.invOn_invFunOn.1 hz⟩
  · intro u hu v hv
    have hh : cosh (dist (f u) (f v)) = cosh (dist u v) := by
      rw [hd _ (hq hu) _ (hq hv),he hu,he hv,metric_cosh]
    exact le_antisymm (not_lt.mp fun hl =>
      hh.symm.not_lt ((CFMP7.Descent.cosh_lt dist_nonneg dist_nonneg).mpr hl))
      (not_lt.mp fun hl => hh.not_lt ((CFMP7.Descent.cosh_lt dist_nonneg dist_nonneg).mpr hl))
  intro u hu
  rw [hm _ (hq hu),he hu];rfl

end CFMPA.Development.Twins
