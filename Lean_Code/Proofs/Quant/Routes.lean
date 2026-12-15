import Lean_Code.Proofs.Quant.Seed

/-! The complete single-star route with n spokes on each side,
including all later stages and projection to chart widths. -/
noncomputable section
namespace CFMPA.Quant.Star
open CFMP7 CFMP7.Flow CFMP7.Ball Finset Real
open CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {x y : V} {n : ℕ}

def Routes (D : Ball.Complex V) (x y : V) (n : ℕ) : Prop :=
  ∃ (B : Batch V) (start : Finset V) (vs : List V),
    (∀ k, 0 ≤ B.w k) ∧ (∑ k, B.w k) = 1 ∧
    start.card = n ∧ (∀ i ∈ start, through B.mid B.w i = 1/(n:ℝ)) ∧
    Trace (through B.mid B.w) (seedList n) vs ∧
    vs.Nodup ∧ Disjoint start vs.toFinset ∧
    start ∪ vs.toFinset = support B.mid B.w ∧ SingleFrozen D x y B

theorem Start.routes [Fintype V] [NeZero n] {marks : Fin n → V} {pick : Spoke n → Fin 4 → V}
    (initial : Start D x y marks pick) {policy : DoubleStep.Pins.Policy V}
    (init : policy initial.pins) (step : SinglePins.Extend D x y policy) : Routes D x y n := by
  have running : SinglePins.Running D x y policy (seedBatch marks) (seedList n) :=
    .inr ⟨_,initial.pins,initial.physical,bills _ _ _,fun _ => init⟩
  obtain ⟨last,nonneg,mass,frozen,same,points,nodup,added,trace⟩ :=
    single_finish step.advances (fun _ => by change (0:ℝ) ≤ 1/(n:ℝ); positivity)
      (seed_mass marks) running
  rw [seed_support] at same added
  have start (tip : V) (mem : tip ∈ univ.image marks) : through last.mid last.w tip = 1/(n:ℝ) := by
    obtain ⟨idx,hit,rfl⟩ := mem_image.mp mem
    exact (same _ (mem_image_of_mem _ hit)).trans (seed_load initial.inj idx)
  refine ⟨last,_,points,nonneg,mass,by simp [card_image_of_injective _ initial.inj],
    start,trace,nodup,?_,?_,frozen⟩
  · rw [added]
    exact disjoint_left.mpr fun _ mem later => (mem_sdiff.mp later).2 mem
  rw [added]
  apply union_sdiff_of_subset
  intro tip mem
  exact (through_pos _ _ nonneg _).mp (by rw [start tip mem]; simp [NeZero.pos n])

variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {P : Realization.Pairing T}
open ShellRoute

theorem actual (src : Stage Q) (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    {u v : src.V} (inside : inner src.ball u v) (hn : 7 ≤ n)
    (size : n ≤ valence src.ball u v) : Routes src.ball u v n := by
  haveI : NeZero n := ⟨by omega⟩
  have large := StepTower.high seven rel
  obtain ⟨marks,inj,faces⟩ := link_embedding _ (size.trans (valence_le_link src.ok inside.1))
  obtain ⟨prev,⟨seed⟩⟩ := Star.single seven rel (src:=src) inside inj (fun i => mem_link.mp (faces i))
  obtain ⟨aux,⟨step⟩⟩ := prev.rise large
  apply (seed.start step).routes (policy:=board src {u,v}) _
    (single_extend large (sorts src large) u v)
  exact ⟨prev,aux,step,seed.display step,seed.safe step,seed.covered,.inl (fun _ => trivial)⟩

open Annulus

theorem Routes.bound {v : Tet V} {a : V → Spec.V4}
    (h : Routes D (v 0) (v 1) n) (hn : 7 ≤ n) (hne : v 0 ≠ v 1) (C : Annulus.Chart D v a) :
    n*C.H < 25.1 := by
  obtain ⟨F,start,vs,hw,hm,hs,hi,tr,nodup,hd,he,hf⟩ := h
  refine star_estimate hn hs hi tr nodup hd (rayWidth a) (single_projection hw hm ?_) (chart_charge C _)
  intro k hk
  have hr := radial_chain _ _ C.radial (hf k hk)
  rw [C.left_width,C.right_width] at hr
  have h0 : C.middle (v 0) = 0 := by simp [Annulus.Chart.middle]
  have h1 : C.middle (v 1) = C.H := by simp [Annulus.Chart.middle,hne.symm]
  rw [h0,h1,zero_sub,abs_neg,abs_of_pos C.pos, cost_on_support _ _ (start ∪ vs.toFinset)
    (fun i hi => by rw [he]; exact (mem_support _ _ _).mpr ⟨k,hk,hi⟩)] at hr
  simpa using hr

end CFMPA.Quant.Star
