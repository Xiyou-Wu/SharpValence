import Lean_Code.Foundations.Flow.PanelChartSafe

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep ShellRoute
open scoped Classical

variable {V : Type} {ball : Ball.Complex V} {axis : Tet V} {split : Split V}

def Selected.pins (chosen : Selected ball axis split) (pick : Map4 V) (flags : Slot → Bool) :
    Pins (revised ball axis split pick flags) where
  atEnd key := endAt (DoubleStep.ends axis split (label (live ball axis split) key))
  distinct _ := (chosen.edge _).1
  hint key := hintAt ball axis split (label (live ball axis split) key)

theorem Selected.pins_eq [Fintype V] (chosen : Selected ball axis split) {pick : Map4 V}
    (layout : Layout ball axis split pick) (flags : Slot → Bool) :
    chosen.pins pick flags = layout.pins flags := rfl

attribute [local instance] Stage.finite Stage.live
namespace Start
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src aux later : Stage Q}
  {home : src.Cell} {which : Pair} {base : aux.Cell} {axis : Tet aux.V}
  {split : Split aux.V} {initial : Split src.V}
  (init : Start src home which aux base axis split initial) (step : Stage.Rise aux later)

local notation "originAxis" => axes home.val which
local notation "activeSet" => live src.ball originAxis initial
local notation "priceFlags" => mask src.ball originAxis initial

def chart : Chart step (rows activeSet priceFlags) := init.menu step activeSet priceFlags

def pick (slot : Slot) (pos : Fin 4) : src.V :=
  if mem : slot ∈ activeSet then (init.chart step).read src (number activeSet ⟨slot,mem⟩) pos
  else originAxis 0

def pins : Pins (revised src.ball originAxis initial (init.pick step) priceFlags) :=
  init.source.pins (init.pick step) priceFlags

theorem pins_eq (layout : Layout src.ball originAxis initial (init.pick step)) :
    init.pins step = layout.pins priceFlags := rfl

def placed : Placed (init.chart step) (src:=src) (init.pins step).atEnd where
  vertex key := endAt (DoubleStep.ends axis split (label activeSet key))
  along key := init.corners (label activeSet key)
  inside key := live_iff.mp (label_mem activeSet key)
  order key := init.site_order (label activeSet key)

theorem pick_label (key : Fin (Fintype.card ↥activeSet)) (pos : Fin 4) :
    init.pick step (label activeSet key) pos = (init.chart step).read src key pos := by
  rw [pick,dif_pos (label_mem activeSet key)]
  simp [label]

def display : Display src step (init.pins step) where
  chart := init.chart step
  place := init.placed step
  lands := init.pick_label step

theorem chart_safe : (init.chart step).Safe := init.menu_safe step activeSet priceFlags

theorem display_safe : (init.display step).chart.Safe := init.chart_safe step

theorem display_wall (key : Fin (Fintype.card ↥activeSet)) (flag : Bool) :
    (init.display step).chart.wall key flag = init.wall step (label activeSet key) flag := rfl

theorem display_vertex (key : Fin (Fintype.card ↥activeSet)) (dir : Bool) :
    (init.display step).place.vertex key dir = endAt (DoubleStep.ends axis split (label activeSet key)) dir := rfl

theorem display_end (key : Fin (Fintype.card ↥activeSet)) (dir : Bool) :
    (init.pins step).atEnd key dir = endAt (DoubleStep.ends originAxis initial (label activeSet key)) dir := rfl

theorem display_row (key : Fin (Fintype.card ↥activeSet)) :
    (revised src.ball originAxis initial (init.pick step) priceFlags).row key =
      (retag priceFlags (label activeSet key)).1 := rfl

theorem display_belt {key other : Fin (Fintype.card ↥activeSet)} {idx : Fin 4}
    (he : label activeSet key = belt idx) (ne : key ≠ other) (flag choice : Bool) :
    (init.display step).chart.wall key flag = (init.display step).chart.wall other choice ↔
      label activeSet other = flank idx flag ∧ choice = false := by
  rw [init.display_wall,init.display_wall,he]
  exact init.belt_iff step (fun eq => ne (label_inj activeSet (he.trans eq.symm)))

theorem display_flank {key other : Fin (Fintype.card ↥activeSet)} {idx : Fin 4} {flag : Bool}
    (he : label activeSet key = flank idx flag) (ne : key ≠ other) (choice : Bool) :
    (init.display step).chart.wall key false = (init.display step).chart.wall other choice ↔
      label activeSet other = belt idx ∧ choice = flag := by
  rw [init.display_wall,init.display_wall,he]
  exact init.flank_iff step (fun eq => ne (label_inj activeSet (he.trans eq.symm)))

theorem legal (large : ∀ edge, 7 ≤ target Q edge) : LegalMap src.ball originAxis initial (init.pick step) where
  edge := init.source.edge
  via slot mem pos := by
    let key := number activeSet ⟨slot,mem⟩
    have read := ((init.placed step).read_ok large key pos).2.1
    rw [← init.pick_label] at read
    change face src.ball (DoubleStep.ends originAxis initial (label activeSet key)).1
      (DoubleStep.ends originAxis initial (label activeSet key)).2 (init.pick step (label activeSet key) pos) at read
    rwa [label_number] at read

end Start
end CFMP7.Flow.SeedPanel
