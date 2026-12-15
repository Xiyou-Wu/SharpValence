import Lean_Code.Proofs.Descent.Chamber

/-! R2 §7. The recovered Lorentz isometry carries every labelled plane
to the one prescribed by the lifted marking. No triangulation, metric
completeness argument, or null set hypothesis is needed on the target. -/
noncomputable section
namespace CFMPA.Descent.Marking.Chamber
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Descent.Rigidity.WallStep
open CFMPA.Kojima Filter Topology Set
variable {W U : Type} {n : W → V4} {m : U → V4}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {p : wallRegion n → X} {q : wallRegion m → Y} {d : X → X → ℝ} {e : Y → Y → ℝ}
  (S : Chamber n p d) (T : Chamber m q e)
  (f : X ≃ₜ Y) (g : wallRegion n ≃ₜ wallRegion m) (pg : ∀ a, q (g a) = f (p a))

private theorem gram_ext {A B : Realization.Gram} (h : A.g = B.g) : A = B := by
  cases A
  cases B
  congr

include S T pg in
theorem recover [CompactSpace X] [CompactSpace Y] (a : Tile n) (ha : Ordinary a.A) :
    ∃ (l : W ≃ U) (L : V4 ≃ₗ[ℝ] V4) (b : Tile m), LinearLift g l L ∧ Ordinary b.A := by
  obtain ⟨l,hl⟩ := Review.Walls.permute_all S.hn T.hn g
  obtain ⟨b,hb,_⟩ := Straight.tile_aux T.hn T.sep (l ∘ a.label) (l.injective.comp a.inj)
  obtain ⟨F,G,r,hg,hF⟩ := coarse_bridge g
    (Family.Deck.general S.cover S.onto S.deck T.deck f g pg)
    (Family.Deck.general T.cover T.onto T.deck S.deck f.symm g.symm
      (fun x => by apply f.injective;rw [← pg,g.apply_symm_apply,f.apply_symm_apply]))
  have planes (i) : F '' plane (n i) = plane (m (l i)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      let v : wallRegion n := ⟨z,S.hn.boundary.2 i hz⟩
      exact (hF v).symm ▸ (hl i v).mp hz
    · intro hx
      let v : wallRegion m := ⟨x,T.hn.boundary.2 (l i) hx⟩
      refine ⟨(g.symm v).val,(hl i _).mpr ?_,(hF _).trans (congrArg Subtype.val (g.apply_symm_apply _))⟩
      rwa [g.apply_symm_apply]
  have sw := walls_of_tile S.hn a
  have tw := walls_of_tile T.hn b
  have tw' : Walls (wallRegion m) (m ∘ l) := by
    refine ⟨tw.closed,tw.inside,fun i => tw.unit _,?_,
      fun i j h => tw.disjoint (l.injective.ne h),fun i => tw.out _⟩
    rw [tw.boundary]
    exact (l.surjective.iUnion_comp (fun i => plane (m i))).symm
  have pr := Coarse.products hg sw tw' (S.null_at_infinity a) (T.null_at_infinity b) planes S.sep
    (fun i j ne => T.sep _ _ (l.injective.ne ne))
  have eq : b.A = a.A := by
    apply gram_ext
    funext i j
    rw [← b.product,← a.product,hb]
    exact pr _ _
  have top : Submodule.span ℝ (Set.range (m ∘ l)) = ⊤ := by
    rw [Function.Surjective.range_comp l.surjective]
    exact span_walls b (eq.symm ▸ ha)
  obtain ⟨L,iso,col⟩ := gram_extension (span_walls a ha) top pr
  exact ⟨l,L,b,⟨iso,col,hl⟩,eq.symm ▸ ha⟩

variable (r : wallRegion n ≃ₜ wallRegion m) {l : W ≃ U} {L : V4 ≃ₗ[ℝ] V4}
    (h : LinearLift g l L) (hr : ∀ x, L (vec x) = vec (r x))
    (u : Tile n) (v : Tile m) (hu : Ordinary u.A)

include S T pg h hr hu v in
theorem action : CommonAction p q g r := by
  intro x y he
  obtain ⟨a,ha,ea⟩ := Family.Deck.transitive S.cover x y he
  let b := (g.symm.trans a).trans g
  have hb (z) : q (b z) = q z := by
    change q (g (a (g.symm z))) = _
    rw [pg,ha,← pg,Homeomorph.apply_symm_apply]
  obtain ⟨A,ia,sa⟩ := S.linear u a ha
  obtain ⟨B,ib,sb⟩ := T.linear v b hb
  have conj (x) : g (a x) = b (g x) := by simp [b]
  have commute := h.conjugate S.hn T.hn u v hu a b A B ia ib sa sb conj
  refine ⟨B.toLinearMap,fun z => ib _ _,?_,?_,?_⟩
  · change B (vec (g x)) = vec (g y)
    rw [sb,← conj,ea]
  · change B (vec (r x)) = vec (r y)
    rw [← hr,← commute,sa,ea,hr]
  · intro x' y' he'
    have eq : b x' = y' := Subtype.ext (Subtype.ext ((sb x').symm.trans he'))
    exact (hb x').symm.trans (congrArg _ eq)

include S T in
theorem project (action : CommonAction p q g r) :
    ∃ F : X → Y, Continuous F ∧ ∀ x, q (r x) = F (p x) := by
  obtain ⟨j,hj⟩ := S.onto.hasRightInverse
  let F (z) := q (r (j z))
  have pr (x) : q (r x) = F (p x) := by
    obtain ⟨_,_,_,hb,he⟩ := action x _ (hj (p x)).symm
    exact he _ _ hb
  have hq := S.cover.isOpenMap.isQuotientMap S.cover.continuous S.onto
  refine ⟨F,hq.continuous_iff.mpr ?_,pr⟩
  rw [show F ∘ p = q ∘ r from funext (fun z => (pr z).symm)]
  exact T.cover.continuous.comp r.continuous

include S T pg h hr hu v in
theorem descend (hv : Ordinary v.A) (A : Set X) (B : Set Y)
    (pa : ∀ x, p x ∈ A → ∃ i, x.val ∈ plane (n i))
    (qb : ∀ i, ∀ y : wallRegion m, y.val ∈ plane (m i) → q y ∈ B) :
    ∃ F : X ≃ₜ Y, (∀ x, q (r x) = F (p x)) ∧
      Nonempty ((⟨f,f.continuous⟩ : C(X,Y)).HomotopyWith ⟨F,F.continuous⟩
        (fun a => Set.MapsTo a A B)) := by
  have act := S.action T f g pg r h hr u v hu
  have rev := T.action S f.symm g.symm (fun x => by
    apply f.injective;rw [← pg,g.apply_symm_apply,f.apply_symm_apply]) r.symm h.symm
    (fun x => by apply L.injective; rw [L.apply_symm_apply,hr,r.apply_symm_apply]) v u hv
  obtain ⟨F,cF,pF⟩ := S.project T g r act
  obtain ⟨G,cG,pG⟩ := T.project S g.symm r.symm rev
  have left : Function.LeftInverse G F := by
    intro x; obtain ⟨x,rfl⟩ := S.onto x
    rw [← pF,← pG,r.symm_apply_apply]
  have right : Function.LeftInverse F G := by
    intro y; obtain ⟨y,rfl⟩ := T.onto y
    rw [← pG,← pF,r.apply_symm_apply]
  refine ⟨⟨⟨F,G,left,right⟩,cF,cG⟩,pF,?_⟩
  have hq := S.cover.isOpenMap.isQuotientMap S.cover.continuous S.onto
  exact homotopy_of_lifts p hq ⟨q,T.cover.continuous⟩
    ⟨g,g.continuous⟩ ⟨r,r.continuous⟩ ⟨f,f.continuous⟩ ⟨F,cF⟩ pg pF act A B
    (by
      intro z hz
      obtain ⟨i,hi⟩ := pa z hz
      refine ⟨l i,(h.plane_iff i z).mp hi,?_⟩
      change lorentz (vec (r z)) _ = 0
      rw [← hr,← h.col,h.iso]
      exact hi) qb

end CFMPA.Descent.Marking.Chamber
