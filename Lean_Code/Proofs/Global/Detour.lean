import Lean_Code.Proofs.Global.RimTree
import Lean_Code.Proofs.Descent.LiftLabels

/-! R2 §4. Detour trees from the full star of any selected lifted edge.
There is no exclusion on the finite window of tiles to avoid at the leaves. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Realization CFMP7.Descent.Rigidity CFMPA.Cover.Layers CFMPA.Descent.Actual
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {Q : Flags.Pairing T}
  (r : Relabel P (Glue.pairing Q)) (sev : Spec.Seven P) {b : T}
  {n : ↥(Labels r b) → Spec.V4} (t : Members Q b → Tile n)
  (hl : ∀ j, (t j).label = label r j)
include sev hl

theorem outer_tree (j : Members Q b) (a : Equiv.Perm Idx)
    (D : Set (Members Q b)) (hD : D.Finite) :
    OuterTree t ((t j).label (a 0)) ((t j).label (a 1)) D
      ((t j).label (a 2)) ((t j).label (a 3)) := by
  let p := (r.σ (base j))
  let v : Fin 4 → Fin 4 := p ∘ a
  have iv : Function.Injective v := p.injective.comp a.injective
  obtain ⟨src,root,tag,straight,star⟩ :=
    SeedStar.single sev r j.val (iv.ne (by decide : (0:Idx) ≠ 1))
  have large := high sev r
  let stage : ℕ → Stage Q := Nat.rec src (fun _ x => (generation large x).choose)
  let s : Series Q := ⟨stage,fun i => Classical.choice (generation large (stage i)).choose_spec⟩
  have same (i) : ∃ c : (s.stage i).Cell, (s.stage i).tag c = j.val := by
    induction i with
    | zero => exact ⟨root,tag⟩
    | succ i ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨_,((s.next i).toLink.tag_lift c).trans hc⟩
  have members (i) (d : (s.stage i).Cell) : idx ((s.stage i).tag d) = b := by
    obtain ⟨c,hc⟩ := same i
    exact (stage_index _ c d).trans ((congrArg idx hc).trans j.property)
  choose f hf fh using fun i => stage_labels r (s.stage i) (members i)
  have inj (i) : Function.Injective (f i) := by
    intro x y he
    apply (s.stage i).liftVertex_injective large
    rw [← hf,← hf,he]
  have keep (i x) : f (i+1) ((s.next i).inc x) = f i x :=
    Subtype.ext ((hf _ _).trans (((s.next i).toLink.liftVertex_inc x).trans (hf _ _).symm))
  have tiles (i) (u : (s.stage i).Cell) :
      ∃ k, ∀ x ∈ Set.range u.val, f i x ∈ Set.range (t k).label := by
    let k : Members Q b := ⟨_,members i u⟩
    refine ⟨k,?_⟩
    intro x hx
    rw [← (s.stage i).verts_range] at hx
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨m,rfl⟩ := (r.σ (base k)).surjective l
    rw [hl]
    exact ⟨m,(fh i u m).symm⟩
  have start (i) : f 0 (root.val (v i)) = (t j).label (a i) := by
    have H := fh 0 root (a i)
    have eq : (⟨(s.stage 0).tag root,members 0 root⟩ : Members Q b) = j := Subtype.ext tag
    rw [eq] at H
    rw [hl]
    change f 0 (src.verts root (v i)) = _ at H
    rwa [straight] at H
  have supp : Set.range root.val =
      {root.val (v 0),root.val (v 1),root.val (v 2),root.val (v 3)} := by
    have he := (Finite.injective_iff_bijective.mp iv).surjective.range_comp root.val
    rw [← he]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl|rfl|h)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,Eq.symm h⟩
  have rim0 := seed_rim root star supp
    ((src.ball.simple _ root.property).ne (iv.ne (by decide)))
  apply tower_tree t s f inj keep tiles _ _ ⟨_,start 0⟩ ⟨_,start 1⟩ D hD _ _
    ⟨_,_,rim0,start 2,start 3⟩
  · exact ⟨(t j).inj.ne (a.injective.ne (by decide)),(t j).inj.ne (a.injective.ne (by decide))⟩
  · exact ⟨(t j).inj.ne (a.injective.ne (by decide)),(t j).inj.ne (a.injective.ne (by decide))⟩

end CFMPA.Quant.Axis.Poles
