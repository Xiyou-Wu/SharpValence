import Lean_Code.Proofs.Local.Equivariance

/-! R2 §12. Rigidity for the word manifolds. Every homeomorphism
is homotopic through maps of pairs to an isometry. The proof passes
through the actual covers, with no external rigidity hypothesis. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMPA.Descent CFMPA.Family
variable {X Y : Type} {P : Pairing X} {Q : Pairing Y} {A : X → Realization.Gram}
    {B : Y → Realization.Gram} {c : Compatible P A} {e : Compatible Q B}
    {d : MetricSpace (Glued c)} {d' : MetricSpace (Glued e)}

theorem Model.quotient (S : Model c d) : IsQuotientMap S.π :=
  S.proj.cover.isOpenMap.isQuotientMap S.proj.cover.continuous S.proj.onto

theorem Model.boundary_iff (S : Model c d) (x : wallRegion S.n) :
    S.π x ∈ boundary c ↔ ∃ i, x.val ∈ plane (S.n i) := by
  obtain ⟨j,u,hu⟩ := S.decomp.cover x.val x.property
  let v : Piece (A (S.base j)) := ⟨u.val,by rw [← S.eq]; exact u.property⟩
  have H := S.proj.marked j u v rfl
  rw [show (⟨_,(S.t j).mem S.hn u⟩ : wallRegion S.n) = x from Subtype.ext hu] at H
  rw [H,point_boundary,← hu]
  have eq (i) : row (A (S.base j)) v.val i = row (S.t j).A u.val i :=
    congrArg (fun G => row G u.val i) (S.eq j).symm
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,((S.t j).mem_plane S.hn u _).mpr ⟨i,rfl,(eq i).symm.trans hi⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨i,_,hi⟩ := ((S.t j).mem_plane S.hn u k).mp hk
    exact ⟨i,(eq i).trans hi⟩

theorem descend (S : Model c d) (T : Model e d') (f : Glued c ≃ₜ Glued e)
    (g r : wallRegion S.n ≃ₜ wallRegion T.n) (pg : ∀ a, T.π (g a) = f (S.π a))
    {q : S.I ≃ T.I} {L : V4 ≃ₗ[ℝ] V4} (h : LinearLift g q L)
    (hr : ∀ x, L (vec x) = vec (r x)) :
    ∃ F : Glued c → Glued e, Continuous F ∧ ∀ x, T.π (r x) = F (S.π x) := by
  obtain ⟨l,hl⟩ := S.proj.onto.hasRightInverse
  let F (z) := T.π (r (l z))
  have p (x) : T.π (r x) = F (S.π x) := by
    obtain ⟨_,_,_,hb,he⟩ := common_action S T f g r pg h hr x _ (hl (S.π x)).symm
    exact he _ _ hb
  refine ⟨F,S.quotient.continuous_iff.mpr ?_,p⟩
  rw [show F ∘ S.π = T.π ∘ r from funext (fun z => (p z).symm)]
  exact T.proj.cover.continuous.comp r.continuous

theorem straighten_base (S : Model c d) (T : Model e d') (f : Glued c ≃ₜ Glued e)
    (g r : wallRegion S.n ≃ₜ wallRegion T.n) (pg : ∀ a, T.π (g a) = f (S.π a))
    {q : S.I ≃ T.I} {L : V4 ≃ₗ[ℝ] V4} (h : LinearLift g q L)
    (hr : ∀ x, L (vec x) = vec (r x)) :
    ∃ F : Glued c ≃ₜ Glued e, (∀ x, T.π (r x) = F (S.π x)) ∧
      Nonempty ((⟨f,f.continuous⟩ : C(Glued c,Glued e)).HomotopyWith ⟨F,F.continuous⟩
        (fun a => Set.MapsTo a (boundary c) (boundary e))) := by
  obtain ⟨F,cF,pF⟩ := descend S T f g r pg h hr
  obtain ⟨G,cG,pG⟩ := descend T S f.symm g.symm r.symm (fun x => by
    apply f.injective;rw [← pg,g.apply_symm_apply,f.apply_symm_apply]) h.symm
    (fun x => by apply L.injective; rw [L.apply_symm_apply,hr,r.apply_symm_apply])
  have left : Function.LeftInverse G F := by
    intro x; obtain ⟨x,rfl⟩ := S.proj.onto x
    rw [← pF,← pG,r.symm_apply_apply]
  have right : Function.LeftInverse F G := by
    intro y; obtain ⟨y,rfl⟩ := T.proj.onto y
    rw [← pG,← pF,r.apply_symm_apply]
  refine ⟨⟨⟨F,G,left,right⟩,cF,cG⟩,pF,?_⟩
  exact Marking.homotopy_of_lifts S.π S.quotient ⟨T.π,T.proj.cover.continuous⟩
    ⟨g,g.continuous⟩ ⟨r,r.continuous⟩ ⟨f,f.continuous⟩ ⟨F,cF⟩ pg pF
    (common_action S T f g r pg h hr) _ _
    (by
      intro z hz
      obtain ⟨i,hi⟩ := (S.boundary_iff z).mp hz
      refine ⟨q i,(h.plane_iff i z).mp hi,?_⟩
      change lorentz (vec (r z)) _ = 0
      rw [← hr,← h.col,h.iso]
      exact hi)
    (fun i z hz => (T.boundary_iff z).mpr ⟨i,hz⟩)

namespace WordSpace
variable {k : ℕ} [NeZero k] {w v : Word k}
    (M : WordSpace w) (N : WordSpace v)

def bd := M.identify ⁻¹' boundary M.c

theorem rigid (hk : 2 ≤ k) (f : M.Space ≃ₜ N.Space) :
    ∃ I : M.Space ≃ᵢ N.Space, Nonempty
      ((⟨f,f.continuous⟩ : C(M.Space,N.Space)).HomotopyWith ⟨I,I.continuous⟩
        (fun a => Set.MapsTo a M.bd N.bd)) := by
  obtain ⟨S⟩ := Family.word_model w hk M.geo M.h M.d M.localPieces
  obtain ⟨T⟩ := Family.word_model v hk N.geo N.h N.d N.localPieces
  let f' := (M.identify.symm.trans f).trans N.identify
  obtain ⟨j,_⟩ := S.surjective (0,0)
  obtain ⟨l,_⟩ := T.surjective (0,0)
  obtain ⟨x,hx,_⟩ := cell_inner (S.t j) (S.ord j) S.hn
  obtain ⟨g,pg⟩ := lift_homeo S.proj.cover T.proj.cover T.proj.onto f' ⟨x,hx⟩
  obtain ⟨q,L,h⟩ := straighten hk M N S T f' g pg
  obtain ⟨r,hr⟩ := h.realize S.hn T.hn (S.t j) (T.t l)
  obtain ⟨F,pF,⟨hom⟩⟩ := straighten_base S T f' g r pg h hr
  let E := (M.identify.trans F).trans N.identify.symm
  have rad : Marking.Radial E := by
    intro z
    let π := M.identify.symm ∘ S.π
    have open_π : IsOpenMap π := M.identify.symm.isOpenMap.comp S.proj.cover.isOpenMap
    have cont_π : Continuous π := M.identify.symm.continuous.comp S.proj.cover.continuous
    obtain ⟨a,rfl⟩ := (M.identify.symm.surjective.comp S.proj.onto) z
    rw [← open_π.map_nhds_eq (cont_π.continuousAt (x := a)),Filter.eventually_map]
    filter_upwards [S.proj.radial a,(r.continuous.tendsto a).eventually
      (T.proj.radial (r a))] with b hb hb'
    have hh := h.iso (vec a) (vec b)
    rw [hr,hr] at hh
    rw [pF,pF] at hb'
    apply Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    exact hb'.trans ((congrArg Neg.neg hh).trans hb.symm)
  have iso := Marking.radial_isometry E rad M.intrinsic N.intrinsic
  refine ⟨⟨E.toEquiv,iso⟩,⟨⟨⟨⟨fun z => N.identify.symm (hom (z.1,M.identify z.2)),?_⟩,
    ?_,?_⟩,?_⟩⟩⟩
  · exact N.identify.symm.continuous.comp (hom.continuous.comp
      (continuous_fst.prodMk (M.identify.continuous.comp continuous_snd)))
  · intro z
    change N.identify.symm (hom (0,M.identify z)) = _
    exact congrArg N.identify.symm (hom.map_zero_left (M.identify z))
  · intro z
    change N.identify.symm (hom (1,M.identify z)) = _
    exact congrArg N.identify.symm (hom.map_one_left (M.identify z))
  · intro t z hz
    exact hom.prop t hz

theorem homeomorphic_iff (hk : 2 ≤ k) :
    Nonempty (M.Space ≃ₜ N.Space) ↔ ∃ a, Shift w v a := by
  rw [← M.isometry_iff N hk]
  exact ⟨fun ⟨f⟩ => ⟨(M.rigid N hk f).choose⟩,fun ⟨I⟩ => ⟨I.toHomeomorph⟩⟩

end WordSpace
end CFMPA.Kojima
