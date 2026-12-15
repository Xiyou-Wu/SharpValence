import Lean_Code.Proofs.Descent.MaxDisplacement
import Lean_Code.Proofs.Family.Deck
import Lean_Code.Proofs.Sharp.Developed

/-! R2 §§7,12. Uniqueness of the isometry in a homotopy class.
An unrestricted homotopy gives an equivariant lift. Its displacement
descends to the compact quotient. No condition on the images of the
boundary during the homotopy and no triangulation are needed. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7.Spec CFMP7.Descent.Rigidity CFMPA.Kojima Filter Topology Set
open scoped unitInterval
variable {X Y W : Type} [MetricSpace X] [MetricSpace Y] {n : W → V4}
  {p : wallRegion n → X}

private theorem lift_product
    (rad : ∀ a, ∀ᶠ b in 𝓝 a, Real.cosh (dist (p a) (p b)) = -lorentz (vec a) (vec b))
    (g : wallRegion n ≃ₜ wallRegion n)
    (hg : ∀ a b, dist (p (g a)) (p (g b)) = dist (p a) (p b)) (x y) :
    lorentz (vec (g x)) (vec (g y)) = lorentz (vec x) (vec y) := by
  have H (k : wallRegion n ≃ₜ wallRegion n)
      (hk : ∀ a b, dist (p (k a)) (p (k b)) = dist (p a) (p b)) (u v) :
      hypDist (k u).val (k v).val ≤ hypDist u.val v.val := by
    refine distance_le k ?_ _ _
    intro z
    filter_upwards [rad z,(k.continuous.tendsto z).eventually (rad (k z))] with w h h'
    rw [hk] at h'
    exact congrArg CFMP7.Hyperbolic.invCosh (h'.symm.trans h)
  have he : hypDist (g x).val (g y).val = hypDist x.val y.val := by
    apply le_antisymm (H g hg _ _)
    simpa using H g.symm (fun a b => by rw [← hg (g.symm a),g.apply_symm_apply,
      g.apply_symm_apply]) (g x) (g y)
  have h := congrArg Real.cosh he
  rw [(hyp_distance _ _).2,(hyp_distance _ _).2,neg_inj] at h
  exact h

private theorem lift_identity [CompactSpace X]
    (hn : WallNormals n) (hp : IsCoveringMap p) (onto : Function.Surjective p)
    (rad : ∀ a, ∀ᶠ b in 𝓝 a, Real.cosh (dist (p a) (p b)) = -lorentz (vec a) (vec b))
    (e : X ≃ᵢ X) (G : C(I × wallRegion n,wallRegion n))
    (h0 : ∀ a, G (0,a) = a) (h1 : ∀ a, p (G (1,a)) = e (p a))
    (proj : ∀ t a b, p a = p b → p (G (t,a)) = p (G (t,b))) (s : wallRegion n) :
    ∀ x, e x = x := by
  let g (x) := G (1,x)
  have cg : Continuous g := G.continuous.comp (continuous_const.prodMk continuous_id)
  have pg (a) : p (g a) = e (p a) := h1 a
  letI := connected_wall s
  obtain ⟨f,cf,pf,ef⟩ := lift_map hp (e.symm.continuous.comp hp.continuous) (g s) s
    (by simp [pg])
  let k : wallRegion n ≃ₜ wallRegion n :=
    ⟨⟨g,f,fun x => congrFun (hp.eq_of_comp_eq (cf.comp cg) continuous_id
      (funext fun a => by simp [pf,pg]) s ef) x,
      fun x => congrFun (hp.eq_of_comp_eq (cg.comp cf) continuous_id
      (funext fun a => by simp [pf,pg]) (g s) (congrArg g ef)) x⟩,cg,cf⟩
  have iso : ∀ a b, lorentz (vec (g a)) (vec (g b)) = lorentz (vec a) (vec b) :=
    lift_product rad k (fun a b => by
      change dist (p (g a)) (p (g b)) = _
      rw [pg,pg,e.dist_eq])
  let d (a) := lorentz (vec a) (vec (g a))
  have cd : Continuous d := by
    have hc : Continuous (fun z : V4 × V4 => lorentz z.1 z.2) := by unfold lorentz;fun_prop
    exact hc.comp ((continuous_subtype_val.subtype_val).prodMk cg.subtype_val.subtype_val)
  have same (a b) (he : p a = p b) : d a = d b := by
    obtain ⟨α,hα,rfl⟩ := Family.Deck.transitive hp a b he
    have move : α (g a) = g (α a) := by
      apply congrFun (hp.eq_of_comp_eq (g₁ := fun t => α (G (t,a)))
        (g₂ := fun t => G (t,α a))
        (α.continuous.comp (G.continuous.comp (continuous_id.prodMk continuous_const)))
        (G.continuous.comp (continuous_id.prodMk continuous_const))
        (funext fun t => (hα _).trans (proj t _ _ he)) 0 (by simp only [h0])) 1
    unfold d
    rw [← move,lift_product rad α (fun u v => by rw [hα,hα])]
  obtain ⟨j,hj⟩ := onto.hasRightInverse
  have hq := hp.isOpenMap.isQuotientMap hp.continuous onto
  have eq (a) : (d ∘ j) (p a) = d a := same _ _ (hj _)
  have cc : Continuous (d ∘ j) := by
    rw [hq.continuous_iff,show (d ∘ j) ∘ p = d from funext eq]
    exact cd
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn ⟨p s,mem_univ _⟩ cc.continuousOn
  have hm (a) : d (j z) ≤ d a := (hz (mem_univ (p a))).trans_eq (eq a)
  have H := maximal_displacement hn g iso _ hm
  intro x
  obtain ⟨a,rfl⟩ := onto x
  rw [← pg,H]

theorem unique_isometry [CompactSpace X] [ConnectedSpace X] {bd : Set X}
    (hb : bd.Nonempty) (h : ∀ x, LocalChart bd x)
    (F G : X ≃ᵢ Y) (hh : ContinuousMap.Homotopic (⟨F,F.continuous⟩ : C(X,Y)) ⟨G,G.continuous⟩) :
    F = G := by
  obtain ⟨W,n,p,hn,hp,onto,met,_⟩ := Development.developed hb h
  have rad (x) : ∀ᶠ y in 𝓝 x, Real.cosh (dist (p x) (p y)) = -lorentz (vec x) (vec y) := by
    obtain ⟨U,hu,hU⟩ := met x
    filter_upwards [hu] with y hy using hU x (mem_of_mem_nhds hu) y hy
  obtain ⟨H⟩ := hh
  let B : C(I × wallRegion n,X) :=
    ⟨fun z => F.symm (H (z.1,p z.2)),F.symm.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (hp.continuous.comp continuous_snd)))⟩
  have h0 (a) : B (0,a) = p (ContinuousMap.id _ a) := by
    change F.symm (H (0,p a)) = p a
    exact (congrArg F.symm (H.map_zero_left _)).trans (F.symm_apply_apply _)
  let L := hp.liftHomotopy B (.id _) h0
  have eq (t a) : p (L (t,a)) = F.symm (H (t,p a)) :=
    congrFun (hp.liftHomotopy_lifts B (.id _) h0) (t,a)
  obtain ⟨x,_⟩ := hb
  obtain ⟨s,_⟩ := onto x
  have he := lift_identity hn hp onto rad (G.trans F.symm) L
    (hp.liftHomotopy_zero B (.id _) h0) (fun a => by rw [eq];exact congrArg F.symm (H.map_one_left _))
    (fun t a b hab => by rw [eq,eq,hab]) s
  ext x
  exact F.symm.injective ((F.symm_apply_apply x).trans (he x).symm)

end CFMPA.Descent.Marking
