import Lean_Code.Foundations.Flow.Transport

/-! R1 revision checks on path data. No claim is made here about a
    topological realization of the example stars. -/
namespace CFMP7.Flow.Examples
open Side Row Finset
noncomputable section

/-- Two visits to one vertex are both charged, independently of direction. -/
theorem revisit : through (fun _ : Unit => [false,true,false]) (fun _ => 1/8) false = 1/4 := by
  norm_num [through, List.count_cons]

theorem detect_too_low : ¬ rate (two N N) ≤ 1.015 := by
  norm_num [rate, cost, D, ratio, Fin.sum_univ_succ]

def emptyMid : Fin 4 → List (Fin 4) := fun _ => []

/-- Frozen spokes have no effect on new points. We keep only the four
    waists here. Each has a different private point, chosen with weight 1. -/
def four : Plan emptyMid := fun e _ => .split waist (fun _ => e)
def amounts : Fin 4 → ℝ :=
  through (newMid emptyMid four) (newWeight emptyMid four fun _ => 1/8)

theorem each (e : Fin 4) : amounts e = 1/8 := by
  unfold amounts
  rw [new_through]
  simp [emptyMid, through, four, Gap.split_gain, fraction_total]

theorem exact_support :
    support (newMid emptyMid four) (newWeight emptyMid four fun _ => 1/8) = univ := by
  ext i
  rw [← through_pos _ _ (weight_nonneg _ _ _ (fun _ => by norm_num)), iff_true_intro (mem_univ i), iff_true]
  change 0 < amounts i
  rw [each]
  norm_num

theorem waist_energy : ∑ i, amounts i ^ 2 = 1/16 := by
  norm_num [each]

def waistEdge : Edge := (waist,1/8)
def choice : Inlet := (waistEdge,0)
def idle : List Inlet := [(waistEdge,1),(waistEdge,2),(waistEdge,3)]

theorem waist_choice : value choice = 1/8 := by
  norm_num [choice, waistEdge, value, fraction, rate, cost, Fin.sum_univ_succ]

theorem match_choices {V : Type} (l : List V) :
    (l.flatMap (fun _ => [choice]) ++ l.flatMap (fun _ => idle)).Perm
      ((List.replicate l.length waistEdge).flatMap outlets) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.replicate_succ, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc]
    exact ((List.perm_append_comm).append_right _).trans (by
      rw [List.append_assoc]; exact List.Perm.append_left idle ih)

theorem four_trace {V : Type} {amounts : V → ℝ} (l : List V) (hl : l.length = 4)
    (each : ∀ i ∈ l, amounts i = 1/8) :
    Trace amounts (doubleSeed (fun _ => true) (fun _ => true)) l := by

  let init := spoke (3/4) (fun _ => true) ++ spoke (3/5) (fun _ => true)
  let r : Joint := .j3 .neither .neither
  let send := fun _ : V => [(firstRow r, value choice),(secondRow r, value choice)]
  change Trace amounts (init ++ List.replicate 4 waistEdge) l
  rw [← hl]
  conv => arg 3; rw [← List.append_nil l]
  refine .step (fun _ => [choice]) send (l.flatMap (fun _ => idle) ++ init.flatMap outlets)
    ?_ ?_ ?_ (List.nil_sublist _) (.stop _)
  · rw [← List.append_assoc, List.flatMap_append]
    exact ((match_choices l).append_right _).trans List.perm_append_comm
  · intro i hi
    rw [each i hi, ← waist_choice]
    exact .priv choice r (by norm_num [r, privateCost, factor, choice, waistEdge, cost])
  · intro i hi
    rw [each i hi]
    norm_num

theorem waist_trace :
    Trace amounts (doubleSeed (fun _ => true) (fun _ => true)) [0,1,2,3] := by
  exact four_trace _ rfl (fun i _ => each i)

theorem waist_budget : Budget univ amounts := by
  have hn : ([0,1,2,3] : List (Fin 4)).Nodup := by decide
  have he : ([0,1,2,3] : List (Fin 4)).toFinset = univ := by decide
  exact he ▸ budget_of_trace waist_trace hn

end
end CFMP7.Flow.Examples
