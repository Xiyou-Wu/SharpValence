import Lean_Code.Proofs.Cover.Truncated

/-! R2 §3 lines 390–393. Truncation triangles at a fixed vertex are joined by
paths in the boundary. Their union is open and closed there, and every
occurring vertex gives a nonempty component. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Winding.Relative
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {U : Type} [Fintype U] {A : Flags.Pairing U}

def front (src : Stage A) (v : ℕ) := {x | x ∈ solid src ∧ x v = 2/3}
theorem in_panel (src : Stage A) {b : Tet src.V} (hb : b ∈ src.ball.blocks) {v : ℕ}
    {x y : Point} (hx : x ∈ panel (support src b) v) (hy : y ∈ panel (support src b) v) :
    JoinedIn (front src v) x y := by
  have H := (convex_panel _ _).isPathConnected ⟨x,hx⟩
  exact (H.joinedIn _ hx _ hy).mono fun _ hz => ⟨⟨b,hb,hz.1⟩,hz.2⟩

theorem along (src : Stage A) {b c : Tet src.V} (hb : b ∈ src.ball.blocks) (v : src.V)
    (steps : Relation.ReflTransGen (Adj src.ball v) b c)
    {x y : Point} (hx : x ∈ panel (support src b) (src.code v))
    (hy : y ∈ panel (support src c) (src.code v)) :
    JoinedIn (front src (src.code v)) x y := by
  induction steps generalizing y with
  | refl => exact in_panel src hb hx hy
  | @tail a d _ had ih =>
    obtain ⟨ha,hd,u,w,o,p⟩ := had
    have ne := (oriented_face ha o).1
    have sva := (orient_triple o).1
    have svd := (orient_triple p).1
    have code (e : Tet src.V) (z : src.V) (hz : z ∈ Set.range e) :
        src.code z ∈ support src e := by
      obtain ⟨i,rfl⟩ := hz
      exact ⟨i,rfl⟩
    exact (ih (foot_mem (code _ _ sva.1) (code _ _ sva.2) (src.code.injective.ne ne))).trans
      (in_panel src hd (foot_mem (code _ _ svd.2) (code _ _ svd.1) (src.code.injective.ne ne)) hy)

theorem panel_vertex {src : Stage A} {b : Tet src.V} {x : Point} {v : ℕ}
    (hx : x ∈ panel (support src b) v) : ∃ w ∈ Set.range b, src.code w = v := by
  obtain ⟨i,hi⟩ := hx.1.2 v (by rw [hx.2];norm_num)
  exact ⟨b i,⟨i,rfl⟩,hi⟩

theorem front_joined (src : Stage A) (v : ℕ) {x y : Point}
    (hx : x ∈ front src v) (hy : y ∈ front src v) : JoinedIn (front src v) x y := by
  obtain ⟨⟨b,hb,hx⟩,ex⟩ := hx
  obtain ⟨⟨c,hc,hy⟩,ey⟩ := hy
  obtain ⟨w,hw,rfl⟩ := panel_vertex (src := src) (b := b) ⟨hx,ex⟩
  obtain ⟨z,hz,eq⟩ := panel_vertex (src := src) (b := c) ⟨hy,ey⟩
  have e := src.code.injective eq
  subst z
  exact along src hb w (star_paths src.shell src.ok.2.2.1 w _ _ hb hc hw hz) ⟨hx,ex⟩ ⟨hy,ey⟩

variable (s : Layers.Series A)
def cap (v : ℕ) : Set ↥(boundary s) := {x | x.val v = 2/3}

theorem cap_nonempty (v : ℕ) : (cap s v).Nonempty ↔ v ∈ vertices s := by
  constructor
  · rintro ⟨x,ex⟩
    obtain ⟨n,b,hb,hx⟩ := Set.mem_iUnion.mp x.property.1
    obtain ⟨w,_,hw⟩ := panel_vertex (src := s.stage n) (b := b) ⟨hx,ex⟩
    exact Set.mem_iUnion.mpr ⟨n,w,hw⟩
  · intro hv
    obtain ⟨n,w,rfl⟩ := Set.mem_iUnion.mp hv
    let src := s.stage n
    obtain ⟨u,z,⟨ne,_,_,b,hb,⟨⟨i,hi⟩,⟨j,hj⟩⟩,_⟩,_⟩ := src.ok.2.1 w
    have H := foot_mem (S := support src b) (v := src.code w) (w := src.code u)
      ⟨i,congrArg src.code hi⟩ ⟨j,congrArg src.code hj⟩ (src.code.injective.ne ne)
    exact ⟨⟨_,Set.mem_iUnion.mpr ⟨n,b,hb,H.1⟩,_,H.2⟩,H.2⟩

theorem cap_clopen (v : ℕ) : IsClopen (cap s v) := by
  have hc : Continuous (fun x : ↥(boundary s) => x.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  refine ⟨isClosed_eq hc continuous_const,?_⟩
  have eq : cap s v = {x : ↥(boundary s) | 1/2 < x.val v} := by
    ext x
    change x.val v = 2/3 ↔ 1/2 < x.val v
    constructor
    · intro h;rw [h];norm_num
    intro h
    obtain ⟨w,hw⟩ := x.property.2
    by_cases ne : v = w
    · rwa [ne]
    obtain ⟨n,b,_,hx⟩ := Set.mem_iUnion.mp x.property.1
    linarith [pair_le hx.1 ne]
  rw [eq]
  exact isOpen_lt continuous_const hc

theorem component {v : ℕ} (x : ↥(boundary s)) (hx : x ∈ cap s v) :
    connectedComponent x = cap s v := by
  refine ((cap_clopen s v).connectedComponent_subset hx).antisymm ?_
  intro y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.property.1
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp y.property.1
  have h := front_joined (s.stage (max i j)) v (x := x.val) (y := y.val)
    ⟨solid_mono s (le_max_left _ _) hi,hx⟩ ⟨solid_mono s (le_max_right _ _) hj,hy⟩
  have sub : front (s.stage (max i j)) v ⊆ boundary s :=
    fun z hz => ⟨Set.mem_iUnion.mpr ⟨max i j,hz.1⟩,v,hz.2⟩
  exact pathComponent_subset_component x (show Joined x y from (h.mono sub).joined_subtype)


theorem caps_inj {v w : ℕ} (h : v ∈ vertices s) (eq : cap s v = cap s w) : v = w := by
  obtain ⟨x,hx⟩ := (cap_nonempty s v).mpr h
  have he : x.val v = 2/3 := hx
  rw [eq] at hx
  have hw : x.val w = 2/3 := hx
  obtain ⟨n,b,_,hc⟩ := Set.mem_iUnion.mp x.property.1
  by_contra ne
  linarith [pair_le hc.1 ne]

def componentEquiv :
    ↥(vertices s) ≃ ↥(Set.range (connectedComponent : ↥(boundary s) → Set ↥(boundary s))) := by
  let f : ↥(vertices s) → ↥(Set.range (connectedComponent : ↥(boundary s) → Set ↥(boundary s))) :=
    fun v => ⟨cap s v.val,by
      obtain ⟨x,hx⟩ := (cap_nonempty s v.val).mpr v.property
      exact ⟨x,component s x hx⟩⟩
  refine Equiv.ofBijective f ⟨fun v _ e => Subtype.ext (caps_inj s v.property
    (congrArg Subtype.val e)),?_⟩
  rintro ⟨_,x,rfl⟩
  obtain ⟨v,hv⟩ := x.property.2
  exact ⟨⟨v,(cap_nonempty s v).mp ⟨x,hv⟩⟩,Subtype.ext (component s x (v := v) hv).symm⟩

theorem different_components {n : ℕ} {u v : (s.stage n).V} (ne : u ≠ v)
    {x y : ↥(boundary s)} (hx : x.val ((s.stage n).code u) = 2/3)
    (hy : y.val ((s.stage n).code v) = 2/3) : connectedComponent x ≠ connectedComponent y := by
  rw [component s x (v := (s.stage n).code u) hx,component s y (v := (s.stage n).code v) hy]
  exact fun h => ne ((s.stage n).code.injective (caps_inj s
    (Set.mem_iUnion.mpr ⟨n,u,rfl⟩) h))

end CFMPA.Cover.Truncated
