import Lean_Code.Foundations.Flow.PanelBits
import Lean_Code.Foundations.Flow.PanelModeBase
import Lean_Code.Foundations.Flow.PanelCover

noncomputable section
namespace CFMP7.Flow.SeedPanel.Start
open Ball Combinatorics Combinatorics.StepTower DoubleStep ShellRoute
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src aux later : Stage Q}
  {home : src.Cell} {which : Pair} {base : aux.Cell} {axis : Tet aux.V}
  {split : Split aux.V} {initial : Split src.V}
  (init : Start src home which aux base axis split initial) (step : Stage.Rise aux later)

local notation "originAxis" => axes home.val which
local notation "pool" => live src.ball originAxis initial
local notation "flags" => mask src.ball originAxis initial
local notation "plan" => revised src.ball originAxis initial (init.pick step) flags

theorem belt_mode (key : Fin (Fintype.card ↥pool)) (zero : (plan).row key = .waist) (flip rev : Bool) :
    (init.pins step).hint key (highSlot flip) = some rev ↔ (init.display step).Partner key flip rev := by
  rw [init.display_row,belt_row_iff] at zero
  obtain ⟨idx,he⟩ := zero
  change hintAt src.ball originAxis initial (label pool key) (highSlot flip) = some rev ↔ _
  rw [he,init.source.belt_hint src.long src.ok]
  constructor
  · rintro ⟨active,rfl⟩
    obtain ⟨other,ho⟩ := (label_exists pool _).mpr active
    have ne : key ≠ other := fun eq => flank_ne idx rev (ho.symm.trans ((congrArg (label pool) eq.symm).trans he))
    refine ⟨other,false,root idx rev,ne,(init.display_belt step he ne rev false).mpr ⟨ho,rfl⟩,?_⟩
    rw [init.display_end,init.display_end,he,ho,init.source.meeting]
    exact ⟨rfl,rfl⟩
  rintro ⟨other,side,back,ne,wall,common⟩
  obtain ⟨ho,_⟩ := (init.display_belt step he ne flip side).mp wall
  rw [init.display_end,init.display_end,he,ho,init.source.meeting] at common
  exact ⟨(label_exists pool _).mp ⟨other,ho⟩,common.1⟩

theorem near_mode (key : Fin (Fintype.card ↥pool)) (flip rev : Bool) :
    (plan).row key = .nearPrivate ∧ flip = false ∧ ((init.pins step).hint key (highSlot flip)).getD false = rev ↔
      (init.display step).WaistPartner key flip rev := by
  rw [init.display_row,init.source.private_iff src.long src.ok]
  change _ ∧ flip = false ∧ (hintAt src.ball originAxis initial (label pool key) (highSlot flip)).getD false = rev ↔ _
  constructor
  · rintro ⟨⟨idx,flag,he,mem⟩,rfl,hint⟩
    obtain ⟨other,ho⟩ := (label_exists pool _).mpr mem
    have ne : key ≠ other := fun eq => flank_ne idx flag (he.symm.trans ((congrArg (label pool) eq).trans ho))
    rw [he,flank_hint] at hint
    refine ⟨other,flag,flag,ne,?_,(init.display_flank step he ne flag).mpr ⟨ho,rfl⟩,?_⟩
    · rw [init.display_row,belt_row_iff]
      exact ⟨idx,ho⟩
    symm
    rw [init.display_end,init.display_end,he,ho,init.source.meeting]
    exact ⟨rfl,hint⟩
  rintro ⟨other,side,back,ne,zero,wall,common⟩
  rw [init.display_row,belt_row_iff] at zero
  obtain ⟨idx,ho⟩ := zero
  obtain ⟨he,hf⟩ := (init.display_belt step ho ne.symm side flip).mp wall.symm
  have sym := common.symm
  rw [init.display_end,init.display_end,he,ho,init.source.meeting] at sym
  refine ⟨⟨idx,side,he,(label_exists pool _).mp ⟨other,ho⟩⟩,hf,?_⟩
  rw [he,flank_hint]
  exact sym.2

theorem honest (large : ∀ edge, 7 ≤ target Q edge) : (init.display step).Honest :=
  (init.display step).honest_panel large (init.display_safe step)
    (revised_loaded src.ball originAxis initial (init.pick step) flags)
    (init.belt_mode step) (fun key _ => init.near_mode step key)

include init in
theorem run (large : ∀ edge, 7 ≤ target Q edge) : Ball.Run src.ball originAxis := by
  obtain ⟨later,⟨rise⟩⟩ := aux.rise large
  exact init.finish large (pins:=init.pins rise) rfl (init.display rise) (init.display_safe rise) (init.honest rise large)

end CFMP7.Flow.SeedPanel.Start
