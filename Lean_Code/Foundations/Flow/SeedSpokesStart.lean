import Lean_Code.Foundations.Flow.SeedSpokesChart

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Wave Spokes Finset Curvature
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src prev aux : Stage Q}
  {x y : src.V} {marks : Fin 7 → src.V}

theorem Placed.private_excludes {size : ℕ} {rows : Fin size → Row} {step : Stage.Rise prev aux}
    {chart : Chart step rows} {ends : Legs src size} (place : Placed chart (src := src) ends)
    (large : ∀ axis, 7 ≤ target Q axis) (key : Fin size) {slot : Fin 4} (small : slot < 2)
    {wing : src.V} (seen : wing ∈ prev.overlap src)
    (one : Wave.Edge src.ball (ends key false) wing) (two : Wave.Edge src.ball (ends key true) wing) :
    ¬Wave.Edge src.ball wing (chart.read src key slot) := by
  intro touch
  obtain ⟨_,tri,_,branches⟩ := place.read_ok large key slot
  obtain ⟨_,_,_,_,_,_,block,mem,front,back,side,tip⟩ := Wave.clique (from_long src.long) src.shell
    (Wave.front tri) one (Wave.front (edge_symm tri)) two (Wave.front (Wave.turn tri)) touch
  let home : src.Cell := ⟨block,mem⟩
  have pair := place.along key
  have along := (pair.inc step.toLink).swap
  have move := along.transfers large (pair.inner_inc step.toLink)
  have both : contains home.val (ends key false) (ends key true) := ⟨front,back⟩
  obtain ⟨cell,⟨_,_,corners⟩,_⟩ := move.cells home both
  have mapped {point : src.V} (hit : point ∈ Set.range home.val) :
      aux.recenter src point ∈ Set.range cell.val := by
    rw [← src.verts_range] at hit
    obtain ⟨idx,rfl⟩ := hit
    rw [← aux.verts_range]
    exact ⟨idx,congrFun corners idx⟩
  have landed := mapped tip
  rw [((branches false).swap.ends large).2] at landed
  have part := step.layer.private_only step.done (chart.own key small) cell.property landed
  have old : aux.recenter src wing ∈ Set.range step.inc := by
    obtain ⟨vertex,eq⟩ := seen
    have hit := move.covered (show wing ∈ src.edgeStar (ends key false) (ends key true) from
      ⟨home,both,side⟩)
    exact ⟨vertex,aux.liftVertex_injective large ((step.toLink.liftVertex_inc vertex).trans
      (eq.trans (aux.lift_recenter src hit).symm))⟩
  have close := step.layer.old_in_cell part (step.old.mpr old) (mapped side)
  rw [step.left,step.right] at close
  have first : aux.recenter src (ends key false) ≠ aux.recenter src wing :=
    fun he => one.1 (move.inj ⟨home,both,front⟩ ⟨home,both,side⟩ he)
  have last : aux.recenter src (ends key true) ≠ aux.recenter src wing :=
    fun he => two.1 (move.inj ⟨home,both,back⟩ ⟨home,both,side⟩ he)
  rw [(along.ends large).1] at first
  rw [(along.ends large).2] at last
  rcases place.order key with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha] at first <;> rw [hb] at last
  · exact close.elim first.symm last.symm
  exact close.elim last.symm first.symm

namespace SeedSpokes.Seed
variable (seed : Seed src prev x y marks) (step : Stage.Rise prev aux)

include seed in
theorem axis_face (side : Fin 2) {point : src.V}
    (tri : face src.ball (root x y side) (root y x side) point) : point ∈ prev.overlap src := by
  unfold root at tri
  split at tri
  · exact seed.covers tri
  exact seed.covers (Curvature.swap tri)

theorem distinct (key : Fin (count src x y marks)) : Function.Injective ((seed.chart step).read src key) := by
  have pos (slot : Fin 4) : 0 < fraction (.two .N .N) slot := by
    apply mul_pos (rate_bounds _).1
    apply inv_pos.mpr
    fin_cases slot <;> norm_num [cost,Flow.D,ratio]
  intro first second eq
  have he := ((seed.place step).read_eq seed.large).mp eq
  exact congrArg Prod.snd ((seed.chart step).same_key (first := (key,first)) (second := (key,second))
    (pos first) (pos second) he rfl)

theorem options (key : Fin (count src x y marks)) :
    let side := (label src x y marks key).val
    Options src.ball (root x y side.2) (root y x side.2) (marks side.1) ((seed.chart step).read src key) := by
  intro side
  refine ⟨seed.distinct step key,?_⟩
  intro slot
  have axis := arm_face seed.faces side
  obtain ⟨_,tri,fresh,_⟩ := (seed.place step).read_ok seed.large key slot
  change face src.ball (root x y side.2) (marks side.1) ((seed.chart step).read src key slot) at tri
  constructor
  · apply outside_clear tri
    rintro (eq|edge)
    · apply fresh
      rw [← eq]
      unfold root
      split
      · exact seed.seen.2
      exact seed.seen.1
    exact fresh (seed.axis_face side.2 (Wave.flag (from_long src.long) src.shell (Wave.front axis)
      edge (Wave.front (edge_symm tri))))
  intro rival
  by_cases small : slot < 2
  · obtain ⟨wing,member,hit⟩ := mem_biUnion.mp rival
    obtain ⟨one,back,two⟩ := mem_third.mp member
    have seen := seed.axis_face side.2 (Wave.flag (from_long src.long) src.shell (Wave.front axis) back one)
    exact ((seed.place step).private_excludes seed.large key small seen one two
      (mem_third.mp (mem_erase.mp hit).2).2.2).elim
  omega

theorem arms : Arms src.ball x y marks (seed.pick step) := by
  intro side mem
  rw [pick,dif_pos mem]
  have good := seed.options step (number (activeSpokes src.ball x y marks) ⟨side,mem⟩)
  simpa only [label,Equiv.symm_apply_apply] using good

theorem start : Start src.ball x y marks (seed.pick step) :=
  ⟨seed.inj,seed.faces,seed.arms step,(seed.arms step).layout src.long seed.inj seed.faces⟩

end SeedSpokes.Seed
end CFMP7.Flow.ShellRoute
