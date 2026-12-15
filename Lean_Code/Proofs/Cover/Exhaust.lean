import Lean_Code.Proofs.Cover.Panels

/-! R2 Proposition 3.1, interior exhaustion. Two positive barycentric
coordinates determine an open neighborhood. In the next generation their
edge is internal and all its incident tetrahedra persist without additions. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Filter
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {U : Type} [Fintype U] {A : Flags.Pairing U} {src dst : Stage A}
  (g : Stage.Link src dst)

theorem valence_stable {u v : src.V} (hi : Ball.inner src.ball u v) :
    valence dst.ball (g.inc u) (g.inc v) = valence src.ball u v := by
  obtain ⟨b,hb,hu,hv⟩ := hi.2.1
  let c : src.Cell := ⟨b,hb⟩
  have hi' := g.inner hi.1 hb ⟨hu,hv⟩
  have ex (p : src.V) (hp : p ∈ Set.range b) : ∃ i, src.verts c i = p :=
    ⟨src.num c p,src.verts_num c hp⟩
  obtain ⟨i,rfl⟩ := ex u hu
  obtain ⟨j,rfl⟩ := ex v hv
  rw [← g.verts_lift,← g.verts_lift] at hi' ⊢
  rw [dst.degree_at _ hi',src.degree_at _ hi,g.tag_lift]

theorem blocks_stable {u v : src.V} (hi : Ball.inner src.ball u v) :
    dst.ball.blocks.filter (fun b => contains b (g.inc u) (g.inc v)) =
      (src.ball.blocks.filter (fun b => contains b u v)).image (fun b => g.inc ∘ b) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨g.mem ha,(contains_embed _ _ _ _).mpr h⟩
  · have inj : Function.Injective (fun b : Tet src.V => g.inc ∘ b) :=
      fun _ _ he => funext (fun i => g.inc.injective (congrFun he i))
    rw [Finset.card_image_of_injective _ inj]
    exact (valence_stable g hi).le

def Captured (src : Stage A) (a b : ℕ) (D : Set Point) : Prop :=
  ∃ u v : src.V, src.code u = a ∧ src.code v = b ∧ Ball.inner src.ball u v ∧
    ∀ c ∈ src.ball.blocks, contains c u v → cell (support src c) ⊆ D

include g in
theorem persists {a b : ℕ} {D : Set Point} (h : Captured src a b D) : Captured dst a b D := by
  obtain ⟨u,v,rfl,rfl,hi,hold⟩ := h
  obtain ⟨t,ht,huv⟩ := hi.2.1
  refine ⟨g.inc u,g.inc v,g.code _,g.code _,g.inner hi.1 ht huv,?_⟩
  intro c hc hp
  have hm : c ∈ dst.ball.blocks.filter (fun t => contains t (g.inc u) (g.inc v)) := Finset.mem_filter.mpr ⟨hc,hp⟩
  rw [blocks_stable g hi] at hm
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hd,hp'⟩ := Finset.mem_filter.mp hd
  have he : support dst (g.inc ∘ d) = support src d :=
    congrArg Set.range (funext fun i => g.code (d i))
  rw [he]
  exact hold _ hd hp'

theorem captured_mem {a b : ℕ} {D : Set Point} (h : Captured src a b D)
    {x : Point} (hx : x ∈ solid src) (ha : 0 < x a) (hb : 0 < x b) : x ∈ D := by
  obtain ⟨u,v,rfl,rfl,_,hold⟩ := h
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨i,hi⟩ := hx.2 _ ha.ne'
  obtain ⟨j,hj⟩ := hx.2 _ hb.ne'
  exact hold c hc ⟨⟨i,src.code.injective hi⟩,⟨j,src.code.injective hj⟩⟩ hx

variable (s : Layers.Series A)
def layer (n : ℕ) : Set ↥(K s) := {x | x.val ∈ solid (s.stage n)}

theorem mono : Monotone (layer s) := fun _ _ h _ hx => solid_mono s h hx

theorem interior_step (n : ℕ) : layer s n ⊆ interior (layer s (n+1)) := by
  intro x hx
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨a,b,ne,ha,hb⟩ := two_positive hx.1
  obtain ⟨i,rfl⟩ := hx.2 a ha.ne'
  obtain ⟨j,rfl⟩ := hx.2 b hb.ne'
  let a := (s.stage n).code (c i)
  let b := (s.stage n).code (c j)
  let O : Set ↥(K s) := {y | 0 < y.val a ∧ 0 < y.val b}
  have ho : IsOpen O := (isOpen_lt continuous_const
    ((continuous_apply a).comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const ((continuous_apply b).comp continuous_subtype_val))
  refine mem_interior.mpr ⟨O,?_,ho,ha,hb⟩
  rintro y ⟨hya,hyb⟩
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp y.property
  rcases le_total m (n+1) with le|le
  · exact solid_mono s le hm
  have h : Captured (s.stage m) a b (solid (s.stage (n+1))) := by
    clear hm
    induction le with
    | refl =>
      let l := (s.next n).toLink
      exact ⟨l.inc (c i),l.inc (c j),l.code _,l.code _,
        l.inner (fun e => ne (congrArg (s.stage n).code e)) hc ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,
        fun t ht _ _ hy => ⟨t,ht,hy⟩⟩
    | @step k _ ih => exact persists (s.next k).toLink ih
  exact captured_mem h hm hya hyb

theorem fills (x : ↥(K s)) : ∃ n, x ∈ layer s n := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp x.property
  exact ⟨n,hn⟩

theorem compact_eventually {C : Set ↥(K s)} (hc : IsCompact C) :
    ∀ᶠ n in atTop, C ⊆ interior (layer s n) := by
  let V := fun i => interior (layer s i)
  have covers : C ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨n,hn⟩ := fills s x
    exact Set.mem_iUnion.mpr ⟨n+1,interior_step s n hn⟩
  have monoV : Monotone V := fun _ _ h => interior_mono (mono s h)
  obtain ⟨n,hn⟩ := hc.elim_directed_cover V (fun _ => isOpen_interior) covers monoV.directed_le
  exact (eventually_ge_atTop n).mono fun _ h => hn.trans (monoV h)

end CFMPA.Cover.Truncated
