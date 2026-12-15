import Lean_Code.Proofs.Hessian.Germ
import Lean_Code.Proofs.Sharp.ModelSpace
import Lean_Code.Foundations.Descent.WallGeodesic

/-! Lift the identity of hyperbolic space to the covering of chart germs,
and use uniqueness of lifts on each geodesically connected ball to
recover a single uniform system of isometries. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric
open scoped Classical

theorem ball_connected (x : Model) (r : ℝ) : IsPreconnected (ball x r) := by
  have side (y : Model) (hy : y ∈ ball x r) : ∃ t ⊆ ball x r, x ∈ t ∧ y ∈ t ∧ IsPreconnected t := by
    obtain ⟨γ,h0,h1,_,hd⟩ := model_geodesic x y
    have hz : (0:ℝ) ∈ Icc 0 (dist x y) := left_mem_Icc.mpr dist_nonneg
    have hc : LipschitzOnWith 1 γ (Icc 0 (dist x y)) :=
      .mk_one (fun u hu v hv => ((hd u hu v hv).trans (Real.dist_eq u v).symm).le)
    refine ⟨γ '' Icc 0 (dist x y),?_,⟨0,hz,h0⟩,⟨dist x y,right_mem_Icc.mpr dist_nonneg,h1⟩,
      isPreconnected_Icc.image γ hc.continuousOn⟩
    rintro _ ⟨t,ht,rfl⟩
    rw [mem_ball,← h0,hd t ht 0 hz,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by rwa [dist_comm])
  refine isPreconnected_of_forall_pair fun y hy z hz => ?_
  obtain ⟨a,ha,hx,hya,hca⟩ := side y hy
  obtain ⟨b,hb,hx',hzb,hcb⟩ := side z hz
  exact ⟨a ∪ b,union_subset ha hb,.inl hya,.inr hzb,hca.union x hx hx' hcb⟩

variable {Z : Type} [MetricSpace Z] {r : ℝ}

private theorem narrow {a : Chart Z r} {p : Model → Z} {s : ℝ} (hs : 0 < s) (h : s ≤ r)
    (he : EqOn a.g p (ball a.x s)) : Good s a.x p := by
  have hx := mem_ball_self (x := a.x) hs
  have sub : ball a.x s ⊆ ball a.x r := ball_subset_ball h
  have hd (z) (hz : z ∈ ball a.x r) : dist (a.g z) (a.g a.x) = dist z a.x :=
    a.good.2 z hz _ (sub hx)
  refine ⟨?_,fun u hu v hv => by rw [← he hu,← he hv]; exact a.good.2 _ (sub hu) _ (sub hv)⟩
  rw [← he hx]
  refine BijOn.congr ?_ he
  refine ⟨fun z hz => ?_,a.good.1.2.1.mono sub,fun z hz => ?_⟩
  · rw [mem_ball,hd _ (sub hz)]
    exact hz
  obtain ⟨y,hy,rfl⟩ := a.good.1.2.2 (ball_subset_ball h hz)
  exact ⟨y,by rwa [mem_ball,← hd y hy],rfl⟩

private theorem agrees (R : Rules Z r) [PreconnectedSpace Model]
    (F : C(Model,Chart Z r)) (h : ∀ z, (F z).x = z) (a : Chart Z r)
    (ha : F a.x = a) : EqOn a.g (fun t => (F t).g t) (ball a.x (r/4)) := by
  letI : PreconnectedSpace ↥(ball a.x (r/4)) :=
    isPreconnected_iff_preconnectedSpace.mp (ball_connected _ _)
  obtain ⟨g,cg,hg,h0⟩ := Chart.section_map R a
  have he : F ∘ (Subtype.val : ↥(ball a.x (r/4)) → Model) = g := by
    apply (Chart.cover R a).eq_of_comp_eq (F.continuous.comp continuous_subtype_val)
      cg _ ⟨a.x,(Chart.self R a).1⟩ (ha.trans h0.symm)
    exact funext fun y => (h _).trans (hg y).2.symm
  intro t ht
  have hm : F t ∈ a.sheet := ((show F t = g ⟨t,ht⟩ from congrFun he ⟨t,ht⟩).symm) ▸ (hg ⟨t,ht⟩).1
  exact hm.2 ⟨ball_subset_ball (by linarith [R.pos] : r/4 ≤ r) ht,
    by rw [h]; exact mem_ball_self R.pos⟩

theorem develop (hr : 0 < r) (x : Model) (f : Model → Z) (hf : Good r x f)
    (ext : ∀ (y : Model) (g : Model → Z) (z : Model), Good r y g → dist z y < r/4 →
      ∃ h, Good r z h ∧ EqOn g h (ball y r ∩ ball z r))
    (uniq : ∀ (y z : Model) (g h : Model → Z), Good r y g → Good r z h →
      (∃ w, w ∈ ball y r ∩ ball z r ∧ g =ᶠ[𝓝 w] h) → EqOn g h (ball y r ∩ ball z r)) :
    ∃ p : Model → Z, p x = f x ∧ ∀ y, Good (r/4) y p := by
  let R : Rules Z r := ⟨hr,ext,uniq⟩
  letI := model_loc
  letI := model_simple
  obtain ⟨a,hx,he⟩ := Chart.make hr x f hf
  obtain ⟨F,⟨ha,h⟩,_⟩ := (Chart.cover R a).existsUnique_continuousMap_lifts
    (ContinuousMap.id Model) x a hx
  have hp (z) : (F z).x = z := congrFun h z
  refine ⟨fun z => (F z).g z,by dsimp only; rw [ha];exact (he (mem_ball_self hr)).symm,fun y => ?_⟩
  have hh := agrees R F hp (F y) (by rw [hp])
  exact (hp y) ▸ narrow (by positivity) (by linarith) hh

end CFMPA.Development
