import Lean_Code.Foundations.Flow.ReducedStages
import Lean_Code.Foundations.Combinatorics.GrowingTower

/-! Retain the actual representatives and the selected subsequence,
so that the development can be constructed from the same lengths. -/
noncomputable section
namespace CFMP7.Assembly.Lifts
open Spec Limits Filter
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}

theorem stages_of_chosen (m : Lifts P U E Γ) (s : m.Exhaustion)
    (p : ∀ n i, (s.level n i).Rep)
    (hc : ∀ n i, Ball.Controlled (s.level n i).ball (p n i).val) (hs : m.Sectors s) :
    m.Stages (fun n => s.lengths n (p n)) := by
  let L := fun n => s.lengths n (p n)
  have hδ (u) : ∀ᶠ n in atTop, 1/3000 < Δ (L n) (m.slot u) := by
    filter_upwards [s.readout u] with n hn
    obtain ⟨i,hi⟩ := hn (p n)
    exact inLevel_of_control (s.level n i) (p n i) hi (hc n i)
  have hedge (e) : ∀ᶠ n in atTop, (0 ≤ L n e ∧ L n e < 4) ∧ 1 < X (L n) e := by
    filter_upwards [s.inner e] with n hn
    obtain ⟨i,x,y,hxy,he⟩ := hn (p n)
    obtain ⟨H,h0,hx,_,h4⟩ := (hc n i).2.2 x y hxy
    have hu := (p n i).property.2.1 x y hxy.1
    rw [if_neg hxy.2.2] at hu
    change L n e = _ at he
    rw [← hx, Hyperbolic.invCosh_cosh h0] at he
    unfold X
    rw [he,hx]
    exact ⟨⟨h0,h4⟩,hu⟩
  refine ⟨fun e => (hedge e).mono fun _ hn => hn.1,hδ,?_⟩
  intro e
  have hu : ∀ᶠ n in atTop, ∀ i, 1/3000 < Δ (L n) (m.slot (m.visit e i)) :=
    Filter.eventually_all.mpr fun _ => hδ _
  filter_upwards [hs e, hu, hedge e] with n hn hd he
  obtain ⟨hi,hloop⟩ := hn (p n) (fun i t ht => ((hc n i).2.1 _ ht).1)
  apply Winding.sector_sum _ (degree_pos P _) _ hi hloop
  intro i
  have hh : 0 < Δ (L n) (m.walk e i) := by
    unfold walk
    rw [rotated_delta]
    exact lt_of_lt_of_le (by norm_num) (hd i).le
  have h0 : 1 < X (L n) (m.walk e i 0) := by rw [m.walk_first]; exact he.2
  exact (Gram.angle_mem h0 (Gram.cosh_ge_one _) (Gram.cosh_ge_one _)
    (Gram.cosh_ge_one _) (Gram.cosh_ge_one _) hh).1


end CFMP7.Assembly.Lifts
