import Lean_Code.Proofs.Local.Geometric

/-! R2 §12. In the intrinsic metric used in §7 even radial local
distance preservation by the covering projection suffices. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open scoped unitInterval
open CFMPA.Descent.Marking
variable {W : Type} {n : W → V4} {Y : Type} [MetricSpace Y]
    {p : wallRegion n → Y}

theorem projection_le (cp : Continuous p)
    (h : ∀ a, ∀ᶠ b in 𝓝 a, dist (p a) (p b) = hypDist a.val b.val)
    (x y : wallRegion n) : dist (p x) (p y) ≤ hypDist x.val y.val := by
  by_cases ne : x.val = y.val
  · have eq := Subtype.ext ne
    subst y
    change dist _ _ ≤ dist (identifyH _) (identifyH _)
    simp
  obtain ⟨γ,h0,h1,hm,hd⟩ := wall_geodesic x.property y.property ne
  let D := hypDist x.val y.val
  have hD : 0 ≤ D := (hyp_distance _ _).1
  let c (t : I) : wallRegion n :=
    ⟨γ (t.val*D),hm _ ⟨mul_nonneg t.property.1 hD,mul_le_of_le_one_left hD t.property.2⟩⟩
  have c0 : c 0 = x := Subtype.ext (by simp [c,h0])
  have c1 : c 1 = y := Subtype.ext (by simp [c,D,h1])
  have iso : Isometry (identifyH ∘ γ) := isometry_iff_dist_eq.mpr
    (fun s t => (hd _ _).trans (Real.dist_eq _ _).symm)
  have hc : Continuous c :=
    ((model_inverse.comp iso.continuous).comp (continuous_subtype_val.mul continuous_const)).subtype_mk _
  let f (t : I) := p (c t)
  have cf : Continuous f := cp.comp hc
  let S := {t : I | dist (f 0) (f t) ≤ t.val*D}
  have closed : IsClosed S := isClosed_le (continuous_const.dist cf)
    (continuous_subtype_val.mul continuous_const)
  have init : (0:I) ∈ S := by simp [S]
  have step (a) (ha : a ∈ S ∩ Set.Ico (0:I) 1) : S ∈ 𝓝[>] a := by
    have H := (hc.tendsto a).eventually (h (c a))
    filter_upwards [mem_nhdsWithin_of_mem_nhds H,self_mem_nhdsWithin] with b hb hlt
    change dist (f 0) (f b) ≤ b.val*D
    apply (dist_triangle _ (f a) _).trans
    have he : dist (f a) (f b) = b.val*D - a.val*D := by
      apply hb.trans
      exact (hd _ _).trans (abs_sub_comm _ _ |>.trans
        (abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
          (show a.val ≤ b.val from le_of_lt hlt) hD))))
    rw [he]
    exact (add_le_add_left (show dist (f 0) (f a) ≤ a.val*D from ha.1) _).trans_eq (by ring)
  have last : (1:I) ∈ S := (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    init step (Set.right_mem_Icc.mpr zero_le_one)
  change dist (p (c 0)) (p (c 1)) ≤ (1:ℝ)*D at last
  rwa [c0,c1,one_mul] at last

private theorem path_cost {Z : Type} [MetricSpace Z] {a b : Y}
    (γ : Path a b) (f : Y → Z) (cf : Continuous (f ∘ γ)) (L : ℝ)
    (h : ∀ u v : I, u ≤ v → dist (γ u) (γ v) ≤ L*(v.val-u.val))
    (hf : ∀ u, ∀ᶠ v in 𝓝 u, dist (f (γ u)) (f (γ v)) = dist (γ u) (γ v)) :
    dist (f a) (f b) ≤ L := by
  let S := {t : I | dist (f a) (f (γ t)) ≤ L*t.val}
  have closed : IsClosed S := isClosed_le (continuous_const.dist cf)
    (continuous_const.mul continuous_subtype_val)
  have init : (0 : I) ∈ S := by simp [S]
  have step (u) (hu : u ∈ S ∩ Ico (0 : I) 1) : S ∈ 𝓝[>] u := by
    have hh : dist (f a) (f (γ u)) ≤ L*u.val := hu.1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hf u), self_mem_nhdsWithin] with v hv hlt
    change dist (f a) (f (γ v)) ≤ L*v.val
    apply (dist_triangle _ (f (γ u)) _).trans
    rw [hv]
    apply (add_le_add hh (h _ _ (le_of_lt hlt))).trans_eq
    ring
  have reach : (1 : I) ∈ S :=
    (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin init step
      (right_mem_Icc.mpr zero_le_one)
  simpa [S] using reach

theorem projection_metric (hp : IsCoveringMap p) (dy : Intrinsic Y)
    (h : ∀ a, ∀ᶠ b in 𝓝 a, Real.cosh (dist (p a) (p b)) = -lorentz (vec a) (vec b))
    (x : wallRegion n) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      Real.cosh (dist (p y) (p z)) = -lorentz (vec y) (vec z) := by
  have he (a) : ∀ᶠ b in 𝓝 a, dist (p a) (p b) = hypDist a.val b.val := by
    filter_upwards [h a] with b hb
    exact Real.cosh_strictMonoOn.injOn dist_nonneg (hyp_distance _ _).1
      (hb.trans (hyp_distance _ _).2.symm)
  obtain ⟨e,hx,ep⟩ := hp.isLocalHomeomorph x
  have eq (a : wallRegion n) : p a = e a := congrFun ep _
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (show p x ∈ e.target from (eq x).symm ▸ e.map_source hx))
  let U := e.source ∩ p ⁻¹' Metric.ball (p x) (r/4)
  have HU : U ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds hx)
    (hp.continuous.continuousAt (Metric.ball_mem_nhds _ (by positivity)))
  refine ⟨U,HU,fun y hy z hz => ?_⟩
  let f (u) := identifyH (e.symm u).val
  have ef (a) (ha : a ∈ e.source) : f (p a) = identifyH a.val := by
    rw [eq];unfold f;rw [e.left_inv ha]
  have hl : hypDist y.val z.val ≤ dist (p y) (p z) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := min (r/4) ε
    have hδ : 0 < δ := lt_min (by positivity) hε
    obtain ⟨γ,hγ⟩ := dy (p y) (p z) δ hδ
    let L := dist (p y) (p z)+δ
    have range (t) : γ t ∈ e.target := by
      have hy' : dist (p y) (p x) < r/4 := hy.2
      have hz' : dist (p z) (p x) < r/4 := hz.2
      have ht := hγ 0 t (unitInterval.nonneg t)
      rw [γ.source,show (0:I).val = (0:ℝ) from rfl,sub_zero] at ht
      have hu := ht.trans (mul_le_of_le_one_right
        (add_nonneg dist_nonneg hδ.le) t.property.2)
      apply hB
      rw [Metric.mem_ball,dist_comm]
      linarith [dist_triangle (p x) (p y) (γ t),dist_triangle (p y) (p x) (p z),
        dist_comm (p x) (p y),dist_comm (p x) (p z),show δ ≤ r/4 from min_le_left _ _]
    have cc : Continuous (e.symm ∘ γ) := continuous_iff_continuousAt.mpr
      fun t => (e.symm.continuousAt (range t)).comp γ.continuous.continuousAt
    have cf : Continuous (f ∘ γ) := identifyH_continuous.comp cc.subtype_val
    have hh := path_cost γ f cf L hγ (by
      intro u
      filter_upwards [(cc.tendsto u).eventually (he (e.symm (γ u)))] with v hv
      have ee (a) : p (e.symm (γ a)) = γ a := (eq _).trans (e.right_inv (range a))
      simpa only [Function.comp_apply,ee] using hv.symm)
    rw [ef _ hy.1,ef _ hz.1] at hh
    exact hh.trans (add_le_add_right (min_le_right _ _) _)
  rw [le_antisymm (projection_le hp.continuous he y z) hl]
  exact (hyp_distance _ _).2

end CFMPA.Kojima
