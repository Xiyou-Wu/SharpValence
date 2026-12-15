import Lean_Code.Foundations.Descent.BoundaryMap
import Lean_Code.Foundations.Descent.AmbientMetric
import Lean_Code.Foundations.Geometry.Center

noncomputable section
namespace CFMP7.Descent.Rigidity.Visual
open Spec Real

def Cone (K : Set H) := ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
  ∃ z ∈ K, ∃ t : ℝ, 0 < t ∧ t • z.val = a • x.val + b • y.val

theorem cone_iff {K : Set H} : Cone K ↔ Convex ℝ (klein '' K) := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
    have px := x.property.2
    have py := y.property.2
    have hp : 0 < a/x.val 0 + b/y.val 0 := by
      rcases lt_or_eq_of_le ha with hh|hh
      · positivity
      have : 0 < b := by linarith
      positivity
    obtain ⟨z,hz,t,ht,eq⟩ := h x hx y hy _ _ (div_nonneg ha px.le) (div_nonneg hb py.le) hp
    have H (i) := congrFun eq i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at H
    have ht0 : t * z.val 0 = 1 := by rw [H,div_mul_cancel₀ _ px.ne',div_mul_cancel₀ _ py.ne',he]
    refine ⟨z,hz,?_⟩
    funext j
    rw [show klein z j = t * z.val j.succ from by rw [← klein_times z, mul_left_comm,ht0,mul_one],H]
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,klein]
    ring
  · intro h x hx y hy a b ha hb he
    have px := x.property.2
    have py := y.property.2
    let s := a*x.val 0 + b*y.val 0
    have hs : 0 < s := by
      unfold s
      rcases lt_or_eq_of_le ha with hh|hh
      · positivity
      have : 0 < b := by linarith
      positivity
    obtain ⟨z,hz,eq⟩ := h (Set.mem_image_of_mem klein hx) (Set.mem_image_of_mem klein hy)
      (show 0 ≤ a*x.val 0/s by positivity) (show 0 ≤ b*y.val 0/s by positivity)
      (by rw [← add_div]; exact div_self hs.ne')
    refine ⟨z,hz,s/z.val 0,div_pos hs z.property.2,?_⟩
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    cases j using Fin.cases with
    | zero => exact div_mul_cancel₀ _ z.property.2.ne'
    | succ i =>
      rw [← klein_times z,← mul_assoc, mul_right_comm,div_mul_cancel₀ _ z.property.2.ne',eq]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,klein]
      field_simp

theorem boost_time (a x : H) :
    Frame.boost a.val x.val 0 = cosh (hypDist a x) := by
  have H := Frame.boost_inner a.val a.val x.val
  rw [Frame.boost_center a.property.1 a.property.2] at H
  rw [(hyp_distance _ _).2,← H]
  simp [lorentz,Frame.pole]

def recenter (a x : H) : H :=
  ⟨Frame.boost a.val x.val,(Frame.boost_inner _ _ _).trans x.property.1,
    by rw [boost_time];exact cosh_pos _⟩

theorem recenter_self (a : H) : (recenter a a).val 0 = 1 := by
  change Frame.boost a.val a.val 0 = 1
  rw [Frame.boost_center a.property.1 a.property.2]; rfl

theorem recenter_distance (a x y : H) :
    hypDist (recenter a x) (recenter a y) = hypDist x y := by
  unfold hypDist recenter
  simp only [Frame.boost_inner]

theorem recenter_inj (a : H) : Function.Injective (recenter a) :=
  fun _ _ h => Subtype.ext ((Frame.boost_bijective a.val).1 (congrArg Subtype.val h))

theorem recenter_convex {K : Set H} (hk : Convex ℝ (klein '' K)) (a : H) :
    Convex ℝ (klein '' (recenter a '' K)) := by
  apply cone_iff.mp
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u v hu hv h
  obtain ⟨z,hz,t,ht,e⟩ := cone_iff.mpr hk x hx y hy u v hu hv h
  refine ⟨_,Set.mem_image_of_mem _ hz,t,ht,?_⟩
  have E := congrArg (Frame.boost a.val) e
  rw [map_smul,map_add,map_smul,map_smul] at E
  exact E

end CFMP7.Descent.Rigidity.Visual
