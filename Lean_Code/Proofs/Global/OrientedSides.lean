import Lean_Code.Proofs.Global.SideGerm
import Lean_Code.Proofs.Hessian.DirDeck

/-! R2 Lemma 7.2. The sign of a lifted face and the opposite
directions of paired boundary darts imply the local side relation. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set Filter Topology
open scoped unitInterval Classical
variable {X Y F : Type} {t : F → Triangle} {β : F → Plane → X}
    {f : X → Y} {label : X → F} (a : SideAtlas t β)

def SideAtlas.atH (j : Dart F) (u : I) : H :=
  ⟨a.edge j u,(t _).positive ((t _).compact.isClosed.frontier_subset
    ((a.sides _ _).mpr ⟨j.2,u,rfl⟩))⟩

/-- Order each edge by the common parameter of the two faces.
The face orientation signs compare this order with the two induced
boundary orientations, which must be opposite. -/
structure OrientedSides (η : F → ℝ) where
  sign : Dart F → ℝ
  reverse : ∀ j, sign (a.mate j) = -sign j
  segment : ∀ j u, u ≠ 0 → u ≠ 1 → K (a.edge j u) ∈
    openSegment ℝ (K (a.edge j 0)) (K (a.edge j 1))
  orientation : ∀ j, ∃ i k l : Fin 3, i ≠ k ∧ k ≠ l ∧ l ≠ i ∧
    (t j.1).vertex i = a.atH j 0 ∧ (t j.1).vertex k = a.atH j 1 ∧
    0 < sign j * η j.1 * orient (a.atH j 0) (a.atH j 1) ((t j.1).vertex l)

variable {a} {η : F → ℝ}

theorem OrientedSides.germ (o : OrientedSides a η) (j : Dart F) (u : I) (h0 : u ≠ 0)
    (h1 : u ≠ 1) :
    ∀ᶠ z in 𝓝 (a.atH j u), z.val ∉ frontier (t j.1).points →
      (z.val ∈ (t j.1).points ↔ 0 < o.sign j * η j.1 * orient (a.atH j 0) (a.atH j 1) z) ∧
        o.sign j * η j.1 * orient (a.atH j 0) (a.atH j 1) z ≠ 0 := by
  obtain ⟨i,k,l,e1,e2,e3,hi,hk,hd⟩ := o.orientation j
  have he := (t j.1).fan_eq e1 e2 e3
  rw [hi,hk] at he
  exact side_germ _ _ _ _ _ _ he hd (o.segment _ _ h0 h1)

private theorem open_up {x : H} {P : H → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∃ U ∈ 𝓝 x.val, ∀ z ∈ U, ∃ w : H, w.val = z ∧ P w := by
  change {z | P z} ∈ 𝓝 x at h
  rw [nhds_subtype] at h
  obtain ⟨U,hu,h⟩ := h
  refine ⟨U ∩ {z | 0 < z.2},inter_mem hu (continuous_snd.continuousAt
    (lt_mem_nhds x.property)),?_⟩
  exact fun z hz => ⟨⟨z,hz.2⟩,rfl,h hz.1⟩

variable [TopologicalSpace Y] {p : Plane → Y}
    (hp : IsCoveringMap (fun x : H => p x.val))
    (h : FaceCharts p t f label β)

include hp h in
theorem SideAtlas.matching (a : SideAtlas t β) (j : Dart F) :
    ∃ γ : Deck p, ∀ u, γ • a.atH j u = a.atH (a.mate j) u := by
  have ep (k : Dart F) (u : I) : f (β k.1 (a.edge k u)) = p (a.atH k u).val :=
    h.lift _ _ ((t _).compact.isClosed.frontier_subset ((a.sides _ _).mpr ⟨k.2,u,rfl⟩))
  have eq (u : I) : p (a.atH j u).val = p (a.atH (a.mate j) u).val := by
    rw [← ep,← ep,a.glue]
  obtain ⟨γ,hγ⟩ := (deck_group p hp _ _).mp (eq 0)
  have hc (j) : Continuous (a.atH j) := (a.cont j).subtype_mk _
  exact ⟨γ,congrFun (hp.eq_of_comp_eq ((deck_continuous p γ).comp (hc j))
    (hc (a.mate j)) (funext fun u => (deck_proj p γ _).trans (eq u)) 0 hγ)⟩

private theorem compare_sign (s e e' d : ℝ)
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (hn : s*e*d ≠ 0) :
    ((0 < s*e*d ↔ 0 < -s*e'*d) ↔ e' = -e) := by
  rcases he with rfl|rfl <;> rcases he' with rfl|rfl <;>
    norm_num at hn ⊢ <;> rcases (mul_ne_zero hn.1 hn.2).lt_or_gt with h|h <;> simp [h,not_lt.mpr h.le]

include hp h in
theorem oriented_sided (act : Action (Deck p))
    (direct : ∀ γ : Deck p, ∀ z : H, 0 < (frame γ z).det)
    (hs : ∀ i, η i = 1 ∨ η i = -1) (o : OrientedSides a η) : Sided p a η := by
  intro j u h0 h1
  obtain ⟨γ,hγ⟩ := a.matching hp h j
  obtain ⟨e,he,ep⟩ := hp.isLocalHomeomorph (a.atH (a.mate j) u)
  have hU : ∀ᶠ z in 𝓝 (a.atH j u), γ • z ∈ e.source :=
    (deck_continuous p γ).continuousAt (e.open_source.mem_nhds (by rw [hγ]; exact he))
  obtain ⟨U,hu,HU⟩ := open_up (hU.and (o.germ j u h0 h1))
  obtain ⟨V,hv,HV⟩ := open_up ((o.germ (a.mate j) u h0 h1).and
    (show ∀ᶠ w in 𝓝 (a.atH (a.mate j) u), w ∈ e.source from e.open_source.mem_nhds he))
  refine ⟨U,hu,V,hv,?_⟩
  intro z hz w hw heq h1 h2
  obtain ⟨z,rfl,hz,hz'⟩ := HU _ hz
  obtain ⟨w,rfl,hw',hw⟩ := HV _ hw
  have ee : γ • z = w := e.injOn hz hw (by
    rw [← ep]
    exact (deck_proj p γ _).trans heq)
  rw [(hz' h1).1,(hw' h2).1,← ee,← hγ,← hγ,
    orient_move act _ _ _ _ (direct _ _),o.reverse]
  exact compare_sign _ _ _ _ (hs _) (hs _) (hz' h1).2

end CFMPA.Sharp
