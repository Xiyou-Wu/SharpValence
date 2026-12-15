import Lean_Code.Foundations.Flow.DoubleStepReopen
import Lean_Code.Foundations.Flow.WaistSteps
import Lean_Code.Foundations.Assembly.WindowLimit

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Combinatorics Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {v t : Tet V}
  {f : Split V} {d : Map4 V}

def TerminalAt (D : Ball.Complex V) (v : Tet V) (f : Split V) (i : Slot) (g : Fin 4 → V) :=
  ∀ k, rim D (ends v f i).1 (g k) ∧ rim D (g k) (ends v f i).2

def piece (D : Ball.Complex V) (v : Tet V) (f : Split V) (d : Map4 V) (i : Slot) : Gap V :=
  sharedPlan (fun _ : Unit => ([] : List V)) (fun _ _ => read (live D v f) i)
    (schedule D v f d).row (schedule D v f d).dst () 0

omit [Fintype V] [DecidableEq V] in
theorem LegalMap.piece (h : LegalMap D v f d) (hc : ∀ i ∈ live D v f, TerminalAt D v f i (d i))
    (i : Slot) (k : Fin 4) :
    ((ends v f i).1 :: ((DoubleStep.piece D v f d i).insert k ++ [(ends v f i).2])).IsChain (rim D) := by
  by_cases hi : i ∈ live D v f
  · simpa [DoubleStep.piece,sharedPlan,read,hi,schedule,Gap.insert] using hc i hi k
  have hr : rim D (ends v f i).1 (ends v f i).2 :=
    Classical.byContradiction fun hn => hi (live_iff.mpr ⟨(h.edge i).1,(h.edge i).2,hn⟩)
  simpa [DoubleStep.piece,sharedPlan,read,hi,Gap.insert] using hr

omit [Fintype V] [DecidableEq V] in
theorem glue {x y z : V} {l r : List V}
    (ha : (x :: (l ++ [y])).IsChain (rim D)) (hb : (y :: (r ++ [z])).IsChain (rim D)) :
    (x :: ((l ++ y :: r) ++ [z])).IsChain (rim D) := by
  induction l generalizing x with
  | nil => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp ha).1,hb⟩
  | cons w l ih =>
    obtain ⟨hw,ht⟩ := List.isChain_cons_cons.mp ha
    exact List.isChain_cons_cons.mpr ⟨hw,ih ht⟩

omit [Fintype V] [DecidableEq V] in
theorem LegalMap.frozen (h : LegalMap D v f d) (hc : ∀ i ∈ live D v f, TerminalAt D v f i (d i)) :
    Frozen D v (schedule D v f d).next := by
  rintro ⟨j | (j | j),g⟩ _
  · exact glue (h.piece hc (.inl (j,0)) (g 0)) (h.piece hc (.inl (j,1)) (g 1))
  · exact glue (h.piece hc (.inr (.inl (j,0))) (g 0)) (h.piece hc (.inr (.inl (j,1))) (g 1))
  have hh := h.piece hc (.inr (.inr j)) (g 0)
  rw [waist_eq] at hh
  exact hh

theorem Layout.finish (h : Layout D v f d) (hl : LongConstruction D)
    (hz : Frozen D v (schedule D v f d).next) : Ball.Run D v := by
  obtain ⟨P,hi,hstep⟩ := init_of_terminal h.legal.reads (h.fresh hl) (h.avoids hl) (h.charges hl) hz
  exact run_of_layers (h.toCore.seed hl) hi hstep

def OneLayer (D : Ball.Complex V) (v : Tet V) :=
  ∃ f, Core D v f ∧ ∀ i ∈ live D v f, ∃ g, Choice D v f i g ∧ TerminalAt D v f i g

theorem OneLayer.run (h : OneLayer D v) (hl : LongConstruction D) : Ball.Run D v := by
  obtain ⟨f,hf,hh⟩ := h
  have aux (i) : ∃ g, i ∈ live D v f → Choice D v f i g ∧ TerminalAt D v f i g := by
    by_cases hi : i ∈ live D v f
    · obtain ⟨g,hg⟩ := hh i hi
      exact ⟨g,fun _ => hg⟩
    exact ⟨fun _ => v 0,fun e => (hi e).elim⟩
  choose d hd using aux
  have hL : Layout D v f d := ⟨hf,fun i hi => (hd i hi).1⟩
  exact hL.finish hl (hL.legal.frozen fun i hi => (hd i hi).2)

def Deep (D : Ball.Complex V) (v : Tet V) :=
  ∀ f, Core D v f → ∃ i ∈ live D v f, ∀ g, Choice D v f i g → ¬ TerminalAt D v f i g

omit [DecidableEq V] in
theorem deep_iff : Deep D v ↔ ¬ OneLayer D v := by
  unfold Deep OneLayer
  push Not
  rfl

omit [Fintype V] [DecidableEq V] in
theorem live_port (p : Arm) (k : Fin 4) : 0 < fraction (row p) k := by
  refine mul_pos (rate_bounds _).1 (inv_pos.mpr ?_)
  unfold row
  split <;> fin_cases k <;> norm_num [cost,Flow.D,ratio]

omit [DecidableEq V] in
theorem Deep.obstruction (hd : Deep D v) (h : Layout D v f d) :
    ∃ i ∈ live D v f, ∃ k, 0 < fraction (ticket i).1 k ∧
      face D (ends v f i).1 (ends v f i).2 (d i k) ∧
      (inner D (ends v f i).1 (d i k) ∨ inner D (d i k) (ends v f i).2) := by
  obtain ⟨i,hi,bad⟩ := hd f h.toCore
  have hh := h.choice i hi
  have aux : ∃ k, 0 < fraction (ticket i).1 k ∧
      ¬ (rim D (ends v f i).1 (d i k) ∧ rim D (d i k) (ends v f i).2) := by
    by_contra! hn
    rcases i with p | (p | j)
    · exact bad _ hh (fun k => hn k (live_port p k))
    · exact bad _ hh (fun k => hn k (live_port p k))
    have hp : 0 < fraction .waist 0 := mul_pos (rate_bounds _).1 (inv_pos.mpr
      (by change (0:ℝ) < 3.089; norm_num))
    exact bad (fun _ => d (.inr (.inr j)) 0) (fun _ => hh 0) (fun _ => hn 0 hp)
  obtain ⟨k,hk,hn⟩ := aux
  have hf := h.legal.via i hi k
  have hx := Wave.front (Curvature.edge_symm hf)
  have hy := (Wave.front (Wave.turn hf)).flip
  refine ⟨i,hi,k,hk,hf,?_⟩
  by_cases hr : rim D (ends v f i).1 (d i k)
  · exact .inr ⟨hy.1,hy.2,fun e => hn ⟨hr,e⟩⟩
  exact .inl ⟨hx.1,hx.2,hr⟩

theorem exceptions (hl : LongConstruction D) (q : Qualified D)
    (reopen : ∀ t ∈ D.blocks, ∀ a : Pair, Inside D t a.1 →
      let v := axes t a
      ¬ Direct D v → Deep D v → ∀ f d, Layout D v f d →
        ∃ I : Invariant V, I (first D v f) (schedule D v f d) ∧ Reopens D v f I) :
    DoubleExceptions D := by
  intro t ht a hi hn
  by_cases hc : OneLayer D (axes t a)
  · exact hc.run hl
  obtain ⟨f,d,h,_,_,_,_,_⟩ := start hl q ht a hi
  obtain ⟨I,hI,hr⟩ := reopen t ht a hi hn (deep_iff.mpr hc) f d h
  exact h.run hl hI hr

theorem shallow_exceptions (hl : LongConstruction D)
    (close : ∀ t ∈ D.blocks, ∀ a : Pair, Inside D t a.1 → ¬ Direct D (axes t a) →
      OneLayer D (axes t a)) : DoubleExceptions D :=
  fun t ht a hi hn => (close t ht a hi hn).run hl

end CFMP7.Flow.DoubleStep

namespace CFMP7.Assembly
open Ball Combinatorics Flow Flow.DoubleStep Winding
open scoped Classical

theorem routed_of_double_step (s : Level) (hl : LongConstruction s.ball)
    (single : ∀ p, Mesh s.ball p → SingleCritical s.ball p)
    (reopen : letI := s.finite
      ∀ t ∈ s.ball.blocks, ∀ a : Pair, Inside s.ball t a.1 →
        let v := axes t a
        ¬ Direct s.ball v → Deep s.ball v → ∀ f d, Layout s.ball v f d →
          ∃ I : Invariant s.V, I (first s.ball v f) (schedule s.ball v f d) ∧ Reopens s.ball v f I) :
    RoutedLevel s := by
  letI := s.finite
  exact ⟨hl.shell,DoubleStep.exceptions hl s.ok reopen,single⟩

end CFMP7.Assembly
