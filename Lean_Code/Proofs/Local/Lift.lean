import Lean_Code.Proofs.Local.Lifting

/-! R2 §12. Lift a homeomorphism by contracting the source wall
region, then recover the entire hyperbolic distance from radial data. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMPA.Descent.Marking
open scoped unitInterval
variable {W U X Y : Type} {n : W → V4} {m : U → V4}

theorem connected_wall (x : wallRegion n) : PathConnectedSpace (wallRegion n) := by
  refine ⟨⟨x⟩,fun a b => ⟨⟨⟨fun t => wallArc t a b,?_⟩,?_,?_⟩⟩⟩
  · exact continuous_wallArc continuous_id continuous_const continuous_const
  · exact Subtype.ext (arc_zero _ _)
  · exact Subtype.ext (arc_one _ _)

section Top
variable [TopologicalSpace X] [TopologicalSpace Y]

theorem lift_map {q : wallRegion m → Y} (hq : IsCoveringMap q)
    {f : wallRegion n → Y} (hf : Continuous f) (x : wallRegion n) (y : wallRegion m)
    (hy : f x = q y) : ∃ g : wallRegion n → wallRegion m, Continuous g ∧
      (∀ a, q (g a) = f a) ∧ g x = y := by
  let G : C(I × wallRegion n,Y) := ⟨fun s => f (wallArc s.1 x s.2),
    hf.comp (continuous_wallArc continuous_fst continuous_const continuous_snd)⟩
  let c := ContinuousMap.const (wallRegion n) y
  have H (a) : G (0,a) = q (c a) :=
    (congrArg f (show wallArc 0 x a = x from Subtype.ext (arc_zero _ _))).trans hy
  let g := hq.liftHomotopy G c H
  have proj (t a) : q (g (t,a)) = f (wallArc t x a) :=
    congrFun (hq.liftHomotopy_lifts G c H) (t,a)
  refine ⟨fun a => g (1,a),g.continuous.comp (continuous_const.prodMk continuous_id),
    fun a => (proj 1 a).trans (congrArg f (Subtype.ext (arc_one _ _))),?_⟩
  have eq (t : I) : wallArc t x x = x := by
    apply Subtype.ext
    apply Subtype.ext
    have hc : chord t x.val x.val = x.val :=
      Convex.combo_self (by ring : 1 - t.val + t.val = 1) _
    change CFMP7.Descent.Rigidity.normalize (chord _ x.val x.val) = _
    simp [hc,CFMP7.Descent.Rigidity.normalize,x.val.property.1]
  exact congrFun (hq.eq_of_comp_eq (g₁ := fun t => g (t,x)) (g₂ := fun _ => y)
    (g.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun t => (proj t x).trans ((congrArg f (eq t)).trans hy))
    0 (hq.liftHomotopy_zero G c H _)) 1

theorem lift_homeo {p : wallRegion n → X} {q : wallRegion m → Y}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (onto : Function.Surjective q) (e : X ≃ₜ Y) (x : wallRegion n) :
    ∃ g : wallRegion n ≃ₜ wallRegion m, ∀ a, q (g a) = e (p a) := by
  obtain ⟨y,hy⟩ := onto (e (p x))
  obtain ⟨g,cg,pg,eg⟩ := lift_map hq (e.continuous.comp hp.continuous) x y hy.symm
  obtain ⟨f,cf,pf,ef⟩ := lift_map hp (e.symm.continuous.comp hq.continuous) y x
    (by simp [hy])
  letI := connected_wall x
  letI := connected_wall y
  refine ⟨⟨⟨g,f,?_,?_⟩,cg,cf⟩,pg⟩
  · exact congrFun (hp.eq_of_comp_eq (cf.comp cg) continuous_id
      (funext fun a => by simp [pf,pg]) x (by simp [eg,ef]))
  · exact congrFun (hq.eq_of_comp_eq (cg.comp cf) continuous_id
      (funext fun a => by simp [pf,pg]) y (by simp [eg,ef]))

end Top

theorem distance_le (g : wallRegion n ≃ₜ wallRegion m)
    (h : ∀ a, ∀ᶠ b in 𝓝 a, hypDist (g a).val (g b).val = hypDist a.val b.val)
    (x y : wallRegion n) : hypDist (g x).val (g y).val ≤ hypDist x.val y.val := by
  by_cases ne : x.val = y.val
  · have eq := Subtype.ext ne
    subst y
    change dist (identifyH _) (identifyH _) ≤ dist (identifyH _) (identifyH _)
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
  let f (t : I) := identifyH (g (c t)).val
  have cf : Continuous f := identifyH_continuous.comp (g.continuous.comp hc).subtype_val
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
  change hypDist (g (c 0)).val (g (c 1)).val ≤ (1:ℝ)*D at last
  rwa [c0,c1,one_mul] at last

end CFMPA.Kojima
