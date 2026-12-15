import Lean_Code.Foundations.Descent.WallGeodesic

/-! R1 §7. Bounds at each point, with no uniform lower bound on
the radius, imply the required global comparison on each component. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

def LocalControl (K : Set H) (L : ℝ) (f : H → H) : Prop :=
  ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, hypDist x y < r →
    hypDist (f x) (f y) ≤ L*hypDist x y

variable {I : Type} {n : I → V4} {f g : H → H} {L : ℝ}

theorem LocalControl.global (hc : LocalControl (wallRegion n) L f) (hL : 0 < L)
    {x y : H} (hx : x ∈ wallRegion n) (hy : y ∈ wallRegion n) :
    hypDist (f x) (f y) ≤ L*hypDist x y := by
  by_cases ne : x = y
  · subst y
    simp [hypDist,Hyperbolic.invCosh,x.property.1,(f x).property.1]
  obtain ⟨γ,h0,h1,hγ,distγ⟩ := wall_geodesic hx hy ne
  let D := hypDist x y
  let T := Set.Icc (0:ℝ) D
  let F (t) := identifyH (f (γ t))
  have loc (t) (ht : t ∈ T) : ∃ r : ℝ, 0 < r ∧
      ∀ s ∈ T, dist s t < r → dist (F t) (F s) ≤ L*dist s t := by
    obtain ⟨r,hr,h⟩ := hc _ (hγ t ht)
    refine ⟨r,hr,fun s hs hst => ?_⟩
    rw [Real.dist_eq,abs_sub_comm,← distγ] at hst ⊢
    exact h _ (hγ _ hs) hst
  have cont : ContinuousOn F T := by
    intro t ht
    obtain ⟨r,hr,h⟩ := loc t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    refine ⟨min r (ε/L),lt_min hr (div_pos hε hL),?_⟩
    intro s hs hst
    rw [dist_comm]
    apply (h s hs (lt_min_iff.mp hst).1).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp (lt_min_iff.mp hst).2
  let S := {t : ℝ | dist (F 0) (F t) ≤ L*t}
  have closed : IsClosed (S ∩ T) := by
    rw [Set.inter_comm]
    have hdist : ContinuousOn (fun t => dist (F 0) (F t)) T := by fun_prop
    exact isClosed_Icc.isClosed_le hdist (continuousOn_const.mul continuousOn_id)
  have he : (0:ℝ) ∈ S := by simp [S]
  have sub : T ⊆ S := by
    apply closed.Icc_subset_of_forall_mem_nhdsWithin he
    rintro t ⟨ht,hl,hr⟩
    obtain ⟨r,hp,h⟩ := loc t ⟨hl,hr.le⟩
    have hu : ∀ᶠ s in 𝓝[>] t, t < s ∧ s < D ∧ dist s t < r := by
      exact Eventually.and self_mem_nhdsWithin
        (((eventually_lt_nhds hr).and (Metric.ball_mem_nhds _ hp)).filter_mono nhdsWithin_le_nhds)
    filter_upwards [hu] with s hst
    have hh := h s ⟨hl.trans hst.1.le,hst.2.1.le⟩ hst.2.2
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hst.1)] at hh
    change dist (F 0) (F t) ≤ L*t at ht
    change dist (F 0) (F s) ≤ L*s
    linarith [dist_triangle (F 0) (F t) (F s)]
  have hh : dist (F 0) (F (hypDist x y)) ≤ L*hypDist x y :=
    sub (Set.right_mem_Icc.mpr (hyp_distance _ _).1)
  unfold F at hh
  rw [h0,h1] at hh
  exact hh

theorem lipschitz_of_local (hL : 1 ≤ L) (map : Set.MapsTo f (wallRegion n) (wallRegion n))
    (left : Set.LeftInvOn g f (wallRegion n)) (hf : LocalControl (wallRegion n) L f)
    (hg : LocalControl (wallRegion n) L g) :
    LipschitzBounds hypDist (wallRegion n) f L := by
  intro x hx y hy
  have hp := zero_lt_one.trans_le hL
  have h := hg.global hp (map hx) (map hy)
  rw [left hx,left hy] at h
  exact ⟨h,hf.global hp hx hy⟩

end
end CFMP7.Descent.Rigidity
