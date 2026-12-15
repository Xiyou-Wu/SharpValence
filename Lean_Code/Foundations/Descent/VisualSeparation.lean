import Lean_Code.Foundations.Descent.VisualStep
import Lean_Code.Foundations.Descent.VisualCenter

noncomputable section
namespace CFMP7.Descent.Rigidity.Visual
open Spec Real

def C (x y : H) := cosh (hypDist x y)

theorem cpos (x y : H) : 0 < C x y := cosh_pos _
theorem csymm (x y : H) : C x y = C y x := by
  unfold C
  rw [(hyp_distance _ _).2,(hyp_distance _ _).2,lorentz_swap]

theorem cheight (x y : H) :
    x.val 0 ≤ 2*y.val 0*C x y ∧ C x y ≤ 4*x.val 0*y.val 0 := height_cosh hyp_distance x y

theorem upper (a x y : H) : C x y ≤ 4*C a x*C a y := by
  have H := (cheight (recenter a x) (recenter a y)).2
  unfold C at H ⊢
  rw [recenter_distance] at H
  exact H.trans_eq (by rw [← boost_time,← boost_time]; rfl)

theorem hyp_eq {d : H → H → ℝ} (hd : Distance d) : d = hypDist := by
  funext x y
  have hh := (hd x y).2.trans (hyp_distance x y).2.symm
  have hp := (hd x y).1
  have hq := (hyp_distance x y).1
  exact le_antisymm (le_of_not_gt fun h => ((cosh_lt hq hp).mpr h).ne hh.symm)
    (le_of_not_gt fun h => ((cosh_lt hp hq).mpr h).ne hh)

theorem hyp_inj {x y : H} (h : hypDist x y = 0) : x = y :=
  congrArg Model.pt (dist_eq_zero.mp (show dist (Model.mk x) (Model.mk y) = 0 from h))

theorem separate {d : H → H → ℝ} (hd : Distance d) {L : ℝ} (hL : 1 ≤ L)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Set H) (f : H → H), Convex ℝ (klein '' K) →
      f '' K = K → LipschitzBounds d K f L →
      ∀ a ∈ K, ∀ x ∈ K, ∀ y ∈ K, η * (C a x*C a y) ≤ C x y - 1 →
      δ * (C (f a) (f x)*C (f a) (f y)) ≤ C (f x) (f y) - 1 := by
  classical
  rw [hyp_eq hd]
  obtain ⟨r,hr,M⟩ := modulus hyp_distance hL (η/3) (by positivity)
  refine ⟨r^2/2,by positivity,?_⟩
  intro K f hk onto hb a ha x hx y hy sep
  let F (z) := recenter (f a) (f z)
  have iid : Set.InjOn F K := by
    intro u hu v hv e
    have hh := (hb _ hu _ hv).1
    rw [recenter_inj _ e,show hypDist (f v) (f v) = 0 from dist_self (Model.mk _),mul_zero] at hh
    exact hyp_inj (le_antisymm hh (hyp_distance _ _).1)
  have hit : F '' K = recenter (f a) '' K := by
    change (recenter (f a) ∘ f) '' K = _
    rw [Set.image_comp,onto]
  let g (w) := if h : w ∈ F '' K then recenter a h.choose else recenter a a
  have inv (u) (hu : u ∈ K) : g (F u) = recenter a u := by
    have h := Set.mem_image_of_mem F hu
    unfold g
    rw [dif_pos h,iid h.choose_spec.1 hu h.choose_spec.2]
  have cv : Convex ℝ (klein '' (F '' K)) := hit.symm ▸ recenter_convex hk (f a)
  have bd : LipschitzBounds hypDist (F '' K) g L := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [inv u hu,inv v hv]
    unfold F
    rw [recenter_distance,recenter_distance]
    exact (hb _ hu _ hv).symm
  have far : r ≤ dist (klein (F x)) (klein (F y)) := by
    by_contra! h
    have H := M _ (F a) g cv (Set.mem_image_of_mem F ha) (recenter_self _)
      (by rw [inv a ha,recenter_self]) bd _ (Set.mem_image_of_mem F hx)
      _ (Set.mem_image_of_mem F hy) h
    rw [inv x hx,inv y hy] at H
    have hi := klein_upper hyp_distance (recenter a x) (recenter a y)
    rw [recenter_distance] at hi
    have hn (z) : (recenter a z).val 0 = C a z := boost_time a z
    rw [hn,hn] at hi
    have hp := mul_pos (cpos a x) (cpos a y)
    exact (not_lt.mpr (le_of_mul_le_mul_right (sep.trans hi) hp)) (by linarith)
  have low := klein_lower hyp_distance (F x) (F y)
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le far 2)
    (mul_pos (F x).property.2 (F y).property.2).le
  have hn (z) : (F z).val 0 = C (f a) (f z) := boost_time _ _
  have final := h1.trans low
  rw [hn,hn] at final
  unfold F at final
  rw [recenter_distance] at final
  unfold C at *
  linarith only [final]

end CFMP7.Descent.Rigidity.Visual
