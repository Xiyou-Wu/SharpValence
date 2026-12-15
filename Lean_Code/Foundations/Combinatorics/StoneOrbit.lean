import Lean_Code.Foundations.Combinatorics.Stone

noncomputable section
namespace CFMP7.Combinatorics.StepTower.Chain
open Flags Links Component Ball Filter Finset
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T} {base : T} (seq : Chain Q base)
attribute [local instance] Stage.finite Stage.live

theorem simple (block : seq.Rock) : Function.Injective block.val.2 := by
  obtain ⟨n,cell,rfl⟩ := (seq.eventually block).exists
  exact (seq.stage n).code.injective.comp ((seq.stage n).simple cell)

def tip (flag : Flag seq.Rock) (side : Bool) := flag.1.1.val.2 (Slot.endVertex flag side)

theorem tip_cross (flag : Flag seq.Rock) (side : Bool) :
    seq.tip (G seq.pairing flag) (!side) = seq.tip flag side := by
  have ne : ∀ i j, vertex (i,j) ≠ i := by decide
  have key := (seq.matching (seq.contact flag.1)).2 (Slot.endVertex flag side) (ne _ _)
  rw [← show Glue.transport seq.pairing flag.1 = Glue.transport (restricted Q)
    (seq.label flag.1.1,flag.1.2) from seq.sheets.transport flag.1] at key
  unfold tip Slot.endVertex
  rw [Slot.G_end]
  unfold Slot.endVertex at key
  rw [Glue.transport_vertex] at key
  exact key.symm

theorem tip_walk (flag : Flag seq.Rock) (side : Bool) (n : ℕ) :
    seq.tip (walk B (G seq.pairing) flag n) side = seq.tip flag side := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,← ih]
    generalize walk B (G seq.pairing) flag n = current
    have he := seq.tip_cross (B current) (!side)
    rw [Bool.not_not] at he
    exact he.trans (congrArg current.1.1.val.2 (Slot.B_end current side))

theorem walk_same (flag : Flag seq.Rock) {i j : ℕ}
    (eq : (walk B (G seq.pairing) flag i).1.1 = (walk B (G seq.pairing) flag j).1.1) :
    walk B (G seq.pairing) flag i = walk B (G seq.pairing) flag j := by
  have same (side : Bool) := (seq.tip_walk flag side i).trans (seq.tip_walk flag side j).symm
  generalize walk B (G seq.pairing) flag i = src at eq same ⊢
  generalize walk B (G seq.pairing) flag j = dst at eq same ⊢
  have ends (side : Bool) : Slot.endVertex src side = Slot.endVertex dst side := by
    have he := same side
    unfold tip at he
    rw [eq] at he
    exact seq.simple _ he
  have uniq : ∀ a b : Local, vertex a = vertex b → vertex (turn a) = vertex (turn b) → a = b := by decide
  have h := uniq (localOf src) (localOf dst) (ends false) (ends true)
  exact Prod.ext (Prod.ext eq (congrArg (fun q : Local => q.1) h)) (congrArg (fun q : Local => q.2) h)

theorem orbit_bound (flag : Flag seq.Rock) {count : ℕ}
    (inj : Function.Injective (fun idx : Fin count => (walk B (G seq.pairing) flag idx.val).1.1)) :
    count ≤ degree (edge Q) (edge Q (seq.down.flag flag)) := by
  let visited := fun idx : Fin count => (walk B (G seq.pairing) flag idx.val).1.1
  have all : ∀ᶠ n in atTop, ∀ idx, visited idx ∈ Set.range (seq.rock n) :=
    eventually_all.mpr fun idx => seq.eventually (visited idx)
  obtain ⟨n,⟨first,hfirst⟩,members⟩ := ((seq.eventually flag.1.1).and all).exists
  choose cells eql using members
  let next := seq.stage (n+1)
  let link := seq.step n
  let start := link.lift first
  let points := next.verts start
  let left := Slot.endVertex flag false
  let right := Slot.endVertex flag true
  have hi : inner next.ball (points left) (points right) := by
    change inner (seq.stage (n+1)).ball ((seq.stage (n+1)).verts (link.lift first) left)
      ((seq.stage (n+1)).verts (link.lift first) right)
    rw [link.verts_lift,link.verts_lift]
    exact link.inner (((seq.stage n).simple first).ne (Slot.distinct_ends flag)) first.property
      ⟨(seq.stage n).verts_mem _ _,(seq.stage n).verts_mem _ _⟩
  have origin : seq.rock (n+1) start = flag.1.1 := (seq.rock_lift n first).trans hfirst
  have present (idx : Fin count) : seq.rock (n+1) (link.lift (cells idx)) = visited idx :=
    (seq.rock_lift n _).trans (eql idx)
  have has (idx : Fin count) (side : Bool) :
      points (Slot.endVertex flag side) ∈ Set.range (link.lift (cells idx)).val := by
    apply (next.stone_mem).mp
    change (seq.rock (n+1) start).val.2 (Slot.endVertex flag side) ∈
      Set.range (seq.rock (n+1) (link.lift (cells idx))).val.2
    rw [origin,present]
    exact ⟨_,seq.tip_walk flag side idx.val⟩
  have size : count ≤ valence next.ball (points left) (points right) := by
    let incident := next.ball.blocks.filter (fun cell => contains cell (points left) (points right))
    let pick : Fin count → ↥incident := fun idx => ⟨_,mem_filter.mpr
      ⟨(link.lift (cells idx)).property,has idx false,has idx true⟩⟩
    have hi' : Function.Injective pick := by
      intro i j he
      have eq : link.lift (cells i) = link.lift (cells j) :=
        Subtype.ext (congrArg (fun entry : ↥incident => entry.val) he)
      apply inj
      exact (present i).symm.trans ((congrArg _ eq).trans (present j))
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective pick hi'
  have tag : next.tag start = seq.label flag.1.1 := congrArg seq.label origin
  refine size.trans_eq ?_
  rw [next.degree_at start hi,tag]
  have he : Glue.lookup (edge (restricted Q)) (seq.label flag.1.1) left right =
      edge (restricted Q) (seq.sheets.flag flag) :=
    Glue.lookup_vertex (edge_connected (restricted Q)) (seq.project flag.1) flag.2
  rw [he]
  rfl

theorem unbranched : seq.down.Unbranched := by
  intro flag
  rw [degree_eq_period Q _ (edge_connected Q)]
  let len := period Q (seq.down.flag flag)
  let visit := walk B (G seq.pairing) flag
  by_contra bad
  have distinguish (i j : Fin (len+1)) (lt : i < j) (he : (visit i).1.1 = (visit j).1.1) : False := by
    have eq := seq.walk_same flag he
    have image := congrArg seq.down.flag eq
    rw [seq.down.flag_walk,seq.down.flag_walk] at image
    have hij : i.val < j.val := lt
    by_cases hj : j.val < len
    · exact walk_lt_ne Q _ _ _ hij hj (congrArg position image)
    have last : j.val = len := by omega
    rw [last] at eq image
    by_cases zero : i.val = 0
    · rw [zero,walk] at eq
      exact bad eq.symm
    unfold len at image
    rw [period_walk] at image
    exact walk_lt_ne Q (seq.down.flag flag) 0 i.val (by omega) (show i.val < len by omega)
      (congrArg position image.symm)
  have bound := seq.orbit_bound flag (count := len+1) (by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => distinguish j i h he.symm)
      (le_of_not_gt fun h => distinguish i j h he))
  rw [degree_eq_period Q _ (edge_connected Q)] at bound
  exact Nat.not_succ_le_self len bound

end CFMP7.Combinatorics.StepTower.Chain
