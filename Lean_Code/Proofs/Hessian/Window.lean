import Lean_Code.Proofs.Volume.AreaLift

/-! Boundary regularity for a continuous vertical band. At a point
with one active constraint, straightening its graph gives a half-plane. -/
noncomputable section
namespace CFMPA.HalfPlane
open Set Filter Topology Metric

abbrev XYWindow := ℝ × ℝ

def GoodEdge (S : Set XYWindow) (z : XYWindow) : Prop :=
  z ∈ closure (interior S) ∧ ∀ U ∈ 𝓝 z, ∃ V ∈ 𝓝 z, V ⊆ U ∧ IsPreconnected (V \ S)

theorem half_edge {S : Set XYWindow} {z : XYWindow} (e : XYWindow ≃ₜ XYWindow) (hz : (e z).2 = 0)
    (h : ∀ᶠ p in 𝓝 z, p ∈ S ↔ 0 ≤ (e p).2) : GoodEdge S z := by
  let W := {p | p ∈ S ↔ 0 ≤ (e p).2}
  have hw : W ∈ 𝓝 z := h
  have sm (U : Set XYWindow) (hu : U ∈ 𝓝 z) :
      ∃ r : ℝ, 0 < r ∧ e ⁻¹' ball (e z) r ⊆ U ∩ W := by
    have hh : e.symm ⁻¹' (U ∩ W) ∈ 𝓝 (e z) :=
      e.symm.continuous.continuousAt (by rw [e.symm_apply_apply]; exact inter_mem hu hw)
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hh
    refine ⟨r,hr,fun p hp => ?_⟩
    exact (e.symm_apply_apply p) ▸ (show e.symm (e p) ∈ U ∩ W from hb hp)
  constructor
  · rw [mem_closure_iff_nhds]
    intro U hu
    obtain ⟨r,hr,hb⟩ := sm U hu
    let x := e.symm ((e z).1,r/2)
    have hx : e x = ((e z).1,r/2) := e.apply_symm_apply _
    have hx' : e x ∈ ball (e z) r := by
      rw [hx,mem_ball,Prod.dist_eq,hz]
      simp only [dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr),max_lt_iff]
      constructor <;> linarith
    refine ⟨x,(hb hx').1,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hp : 0 < (e x).2 := by rw [hx]; exact half_pos hr
    filter_upwards [e.continuous.continuousAt (isOpen_ball.mem_nhds hx'),
      (continuous_snd.comp e.continuous).continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
    exact (show y ∈ S ↔ 0 ≤ (e y).2 from (hb hy).2).mpr (le_of_lt hy')
  intro U hu
  obtain ⟨r,hr,hb⟩ := sm U hu
  let C := ball (e z) r ∩ {p : XYWindow | p.2 < 0}
  have hs : IsLinearMap ℝ (fun p : XYWindow => p.2) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have hc : Convex ℝ C := (convex_ball _ _).inter (convex_halfSpace_lt hs _)
  have he : e ⁻¹' ball (e z) r \ S = e.symm '' C := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      have hh : x ∈ S ↔ 0 ≤ (e x).2 := (hb hx).2
      exact ⟨e x,⟨hx,lt_of_not_ge (hn ∘ hh.mpr)⟩,e.symm_apply_apply _⟩
    rintro ⟨x,⟨hx,hn⟩,rfl⟩
    have hx' : e (e.symm x) ∈ ball (e z) r := by rwa [e.apply_symm_apply]
    have hh : e.symm x ∈ S ↔ 0 ≤ (e (e.symm x)).2 := (hb hx').2
    rw [e.apply_symm_apply] at hh
    exact ⟨hx',fun h' => hn.not_ge (hh.mp h')⟩
  refine ⟨_,e.continuous.continuousAt (ball_mem_nhds _ hr),hb.trans inter_subset_left,?_⟩
  rw [he]
  exact hc.isPreconnected.image _ e.symm.continuous.continuousOn

def above (f : ℝ → ℝ) (hf : Continuous f) : XYWindow ≃ₜ XYWindow where
  toFun p := (p.1,p.2 - f p.1)
  invFun p := (p.1,p.2 + f p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def below (f : ℝ → ℝ) (hf : Continuous f) : XYWindow ≃ₜ XYWindow where
  toFun p := (p.1,f p.1 - p.2)
  invFun p := (p.1,f p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def strip (a b : ℝ) (f g : ℝ → ℝ) : Set XYWindow :=
  {p | a ≤ p.1 ∧ p.1 ≤ b ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1}

theorem strip_edge {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : Continuous f) (hg : Continuous g) (hs : ∀ x ∈ Ioo a b, f x ≠ g x) :
    ∃ K : Set XYWindow, K.Finite ∧ ∀ z ∈ frontier (strip a b f g), z ∉ K →
      GoodEdge (strip a b f g) z := by
  refine ⟨{(a,f a),(a,g a),(b,f b),(b,g b)},by simp,?_⟩
  intro z hz hn
  have hc : IsClosed (strip a b f g) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (hf.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd (hg.comp continuous_fst))))
  obtain ⟨ha,hb,h₁,h₂⟩ := hc.frontier_subset hz
  have h₀ (h : a < z.1) : ∀ᶠ p : XYWindow in 𝓝 z, a < p.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds h)
  have h₃ (h : z.1 < b) : ∀ᶠ p : XYWindow in 𝓝 z, p.1 < b :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds h)
  have h₄ (h : f z.1 < z.2) : ∀ᶠ p : XYWindow in 𝓝 z, f p.1 < p.2 :=
    (hf.comp continuous_fst).continuousAt.eventually_lt continuous_snd.continuousAt h
  have h₅ (h : z.2 < g z.1) : ∀ᶠ p : XYWindow in 𝓝 z, p.2 < g p.1 :=
    continuous_snd.continuousAt.eventually_lt (hg.comp continuous_fst).continuousAt h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.ext_iff] at hn
  rcases ha.eq_or_lt with he|ha
  · have hl := h₁.lt_of_ne (by grind)
    have hu := h₂.lt_of_ne (by grind)
    apply half_edge ((Homeomorph.prodComm ℝ ℝ).trans (above (fun _ => a) continuous_const))
      (show z.1 - a = 0 from sub_eq_zero.mpr he.symm)
    filter_upwards [h₃ (he.symm.trans_lt hab),h₄ hl,h₅ hu] with p hp hq hr
    change (_ ∧ _ ∧ _ ∧ _) ↔ 0 ≤ p.1 - a
    exact ⟨fun h => sub_nonneg.mpr h.1,fun h => ⟨sub_nonneg.mp h,hp.le,hq.le,hr.le⟩⟩
  rcases hb.eq_or_lt with he|hb
  · have hl := h₁.lt_of_ne (by grind)
    have hu := h₂.lt_of_ne (by grind)
    apply half_edge ((Homeomorph.prodComm ℝ ℝ).trans (below (fun _ => b) continuous_const))
      (show b - z.1 = 0 from sub_eq_zero.mpr he.symm)
    filter_upwards [h₀ ha,h₄ hl,h₅ hu] with p hp hq hr
    change (_ ∧ _ ∧ _ ∧ _) ↔ 0 ≤ b - p.1
    exact ⟨fun h => sub_nonneg.mpr h.2.1,fun h => ⟨hp.le,sub_nonneg.mp h,hq.le,hr.le⟩⟩
  have hfg := hs z.1 ⟨ha,hb⟩
  rcases h₁.eq_or_lt with he|hl
  · apply half_edge (above f hf) (show z.2 - f z.1 = 0 from sub_eq_zero.mpr he.symm)
    filter_upwards [h₀ ha,h₃ hb,h₅ (h₂.lt_of_ne (by grind))] with p hp hq hr
    change (_ ∧ _ ∧ _ ∧ _) ↔ 0 ≤ p.2 - f p.1
    exact ⟨fun h => sub_nonneg.mpr h.2.2.1,fun h => ⟨hp.le,hq.le,sub_nonneg.mp h,hr.le⟩⟩
  rcases h₂.eq_or_lt with he|hu
  · apply half_edge (below g hg) (show g z.1 - z.2 = 0 from sub_eq_zero.mpr he.symm)
    filter_upwards [h₀ ha,h₃ hb,h₄ hl] with p hp hq hr
    change (_ ∧ _ ∧ _ ∧ _) ↔ 0 ≤ g p.1 - p.2
    exact ⟨fun h => sub_nonneg.mpr h.2.2.2,fun h => ⟨hp.le,hq.le,hr.le,sub_nonneg.mp h⟩⟩
  apply False.elim (hz.2 (mem_interior_iff_mem_nhds.mpr ?_))
  filter_upwards [h₀ ha,h₃ hb,h₄ hl,h₅ hu] with p hp hq hr hu
  exact ⟨hp.le,hq.le,hr.le,hu.le⟩

end CFMPA.HalfPlane
