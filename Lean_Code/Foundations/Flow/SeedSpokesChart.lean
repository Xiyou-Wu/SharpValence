import Lean_Code.Foundations.Flow.SeedSpokesBase

noncomputable section
namespace CFMP7.Flow.ShellRoute.SeedSpokes
open Ball Combinatorics Combinatorics.StepTower Wave Spokes Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src prev aux : Stage Q}
  {x y : src.V} {marks : Fin 7 → src.V}

abbrev count (src : Stage Q) (x y : src.V) (marks : Fin 7 → src.V) :=
  Fintype.card ↥(activeSpokes src.ball x y marks)

abbrev label (src : Stage Q) (x y : src.V) (marks : Fin 7 → src.V)
    (key : Fin (count src x y marks)) := (number (activeSpokes src.ball x y marks)).symm key

def legs (src : Stage Q) (x y : src.V) (marks : Fin 7 → src.V) : Legs src (count src x y marks) :=
  fun key => endpoint (Start.linePairs x y marks (activeSpokes src.ball x y marks) key)

namespace Seed
variable (seed : Seed src prev x y marks)

def site (key : Fin (count src x y marks)) :=
  Expansion.edgeIndex (seed.spoke (label src x y marks key).val).1

theorem unique : Function.Injective seed.site := by
  intro key other eq
  let one := (label src x y marks key).val
  let two := (label src x y marks other).val
  have same : ({prev.recenter src (root x y one.2),prev.recenter src (marks one.1)} : Finset prev.V) =
      {prev.recenter src (root x y two.2),prev.recenter src (marks two.1)} := congrArg Subtype.val eq
  have apart (first second : Spokes.I) : prev.recenter src (root x y first.2) ≠
      prev.recenter src (marks second.1) := by
    intro he
    have bad := prev.recenter_injOn src seed.large (seed.pole first.2) (seed.overlap.2.2 second.1) he
    unfold root at bad
    split at bad
    · exact (seed.faces second.1).2.1 bad
    exact (seed.faces second.1).2.2.1 bad
  have poleEq : prev.recenter src (root x y one.2) ∈
      ({prev.recenter src (root x y two.2),prev.recenter src (marks two.1)} : Finset prev.V) :=
    same ▸ mem_insert_self _ _
  have markEq : prev.recenter src (marks one.1) ∈
      ({prev.recenter src (root x y two.2),prev.recenter src (marks two.1)} : Finset prev.V) :=
    same ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert,mem_singleton] at poleEq markEq
  have roots := prev.recenter_injOn src seed.large (seed.pole one.2) (seed.pole two.2)
    (poleEq.resolve_right (apart one two))
  have indices := seed.inj (prev.recenter_injOn src seed.large (seed.overlap.2.2 one.1)
    (seed.overlap.2.2 two.1) (markEq.resolve_left (apart two one).symm))
  apply (number (activeSpokes src.ball x y marks)).symm.injective
  refine Subtype.ext (Prod.ext indices ?_)
  change one.2 = two.2
  have ne := seed.inside.1
  unfold root at roots
  split_ifs at roots <;> first | contradiction | exact (ne roots.symm).elim | omega

variable (step : Stage.Rise prev aux)

def chart : Chart step (fun _ : Fin (count src x y marks) => .two .N .N) where
  site := seed.site
  turn := fun _ => false
  unique := seed.unique
  price key := by
    have pair := seed.spoke (label src x y marks key).val
    have price := pair.2
    rcases Expansion.cover pair.1 with ⟨one,two⟩|⟨one,two⟩
    · exact (congrArg₂ (valence prev.ball) one two).symm.trans price
    exact Collar.reverse.trans ((congrArg₂ (valence prev.ball) one two).symm.trans price)

def place : Placed (seed.chart step) (src := src) (legs src x y marks) where
  vertex key dir := prev.recenter src (legs src x y marks key dir)
  along key := (seed.active _ (label src x y marks key).property).2
  inside key := (seed.active _ (label src x y marks key).property).1
  order key := Expansion.cover (seed.spoke (label src x y marks key).val).1

def pick (side : Spokes.I) : Fin 4 → src.V :=
  if mem : side ∈ activeSpokes src.ball x y marks then
    (seed.chart step).read src (number (activeSpokes src.ball x y marks) ⟨side,mem⟩)
  else fun _ => x

theorem lands (key : Fin (count src x y marks)) :
    seed.pick step (label src x y marks key).val = (seed.chart step).read src key := by
  rw [pick,dif_pos (label src x y marks key).property]
  simp only [label,Subtype.coe_eta,Equiv.apply_symm_apply]

end Seed
end CFMP7.Flow.ShellRoute.SeedSpokes
