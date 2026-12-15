import Lean_Code.Proofs.Cover.Gallery

/-! R2 §3 lines 378–385. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Realization CFMP7.Spec
open Set Function Truncated Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) {src : Stage A} (s : Series A)

def used (src : Stage A) (w : Point) : Set src.V := {u | w (src.code u) ≠ 0}

theorem used_subset (b : src.Cell) (x : Model) :
    used src (extend (code r b) x) ⊆ range b.val := by
  intro u hu
  obtain ⟨i,hi⟩ := (extend_mem (code r b) x).2 (src.code u) hu
  rw [← vert_range r b]
  exact ⟨i,src.code.injective hi⟩

theorem joins_symm {V : Type} {L : Set V} {a b : Tet V} (h : Joins L a b) : Joins L b a := by
  obtain ⟨x,y,z,xy,xz,yz,hx,hy,hz,hx',hy',hz',hs⟩ := h
  exact ⟨x,y,z,xy,xz,yz,hx',hy',hz',hx,hy,hz,hs⟩

theorem move_across {b c : src.Cell} (x : Model)
    (hj : Joins (used src (extend (code r b) x)) b.val c.val) :
    ∃ y, extend (code r c) y = extend (code r b) x ∧
      base P (tet c).1 y = base P (tet b).1 x := by
  by_cases ne : b = c
  · subst c; exact ⟨x,rfl,rfl⟩
  obtain ⟨u,v,w,uv,uw,vw,hu,hv,hw,ku,kv,kw,hs⟩ := hj
  rw [← vert_range r b] at hu hv hw
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  obtain ⟨k,rfl⟩ := hw
  obtain ⟨a,ha⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    ∃ a : Fin 4, ∀ l, l ≠ a ↔ l = i ∨ l = j ∨ l = k)
    i j k (fun h => uv (congrArg _ h)) (fun h => uw (congrArg _ h)) (fun h => vw (congrArg _ h))
  have hz : x.val a = 0 := by
    by_contra hn
    have hh : vert r b a ∈ used src (extend (code r b) x) := by
      change extend (code r b) x (code r b a) ≠ 0
      rwa [eval]
    have hm := hs hh
    simp only [mem_insert_iff,mem_singleton_iff,(vert_inj r b).eq_iff] at hm
    exact (ha _).mpr hm rfl
  have hits (l) (hl : l ≠ a) : code r b l ∈ range (code r c) := by
    rw [code_range,Truncated.support,range_comp]
    refine ⟨vert r b l,?_,rfl⟩
    rcases (ha l).mp hl with rfl|rfl|rfl <;> assumption
  obtain ⟨he,hc⟩ := across_face r ne a hits
  refine ⟨_,extend_moved _ a hc x hz,?_⟩
  rw [he]
  exact (base_move P _ _ _ hz).symm

theorem same_stage (b c : src.Cell) (x y : Model)
    (hx : extend (code r b) x = extend (code r c) y) :
    base P (tet b).1 x = base P (tet c).1 y := by
  let w := extend (code r b) x
  let z := base P (tet b).1 x
  let test (a : Tet src.V) := ∃ (ha : a ∈ src.ball.blocks) (v : Model),
    extend (code r (src := src) ⟨a,ha⟩) v = w ∧ base P (tet (src := src) ⟨a,ha⟩).1 v = z
  have step (a) (ha : a ∈ src.ball.blocks) (d) (hd : d ∈ src.ball.blocks)
      (hj : Joins (used src w) a d) (h : test a) : test d := by
    obtain ⟨_,v,he,hv⟩ := h
    obtain ⟨v',h',hz⟩ := move_across r (b := ⟨a,ha⟩) (c := ⟨d,hd⟩) v (by rw [he];exact hj)
    exact ⟨hd,v',h'.trans he,hz.trans hv⟩
  have H := propagate src.shell (used src w) test (fun a ha d hd hj =>
    ⟨step a ha d hd hj,step d hd a ha (joins_symm hj)⟩)
  obtain ⟨_,v,he,hv⟩ := (H _ b.property (used_subset r b x) _ c.property
    (by unfold w;rw [hx];exact used_subset r c y)).mp ⟨b.property,x,rfl,rfl⟩
  have h : v = y := extend_inj (code r c) (he.trans hx)
  subst v
  exact hv.symm

theorem chart_compatible (b c : Tile s) (x y : Model) (hx : chart r s b x = chart r s c y) :
    base P (label s b) x = base P (label s c) y := by
  obtain ⟨d,hd,ed⟩ := later r s (le_max_left b.1 c.1) b.2
  obtain ⟨a,ha,ea⟩ := later r s (le_max_right b.1 c.1) c.2
  unfold label
  rw [← hd,← ha]
  exact same_stage r d a x y (by rw [ed,ea];exact congrArg Subtype.val hx)

end CFMPA.Cover.Charts
