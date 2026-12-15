import Lean_Code.Foundations.Assembly.Exhaust

/-! Compactness and the sector argument require control only for the
    representatives actually used in the exhaustion. In particular no
    terminal trace on every qualified complex is needed here. -/
noncomputable section
namespace CFMP7.Assembly
open Spec Limits Filter
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}

theorem inLevel_of_control (s : Level) (p : s.Rep) {l : E → ℝ} {a : Fin 6 → E}
    (h : InLevel s p (X l ∘ a)) (hc : Ball.Controlled s.ball p.val) :
    1/3000 < Δ l a := by
  obtain ⟨t,ht,he⟩ := h
  have hh := hc.2.1 t ht
  have hb : 1/3000 < Gram.delta (sixAt p.val t 0) (sixAt p.val t 1) (sixAt p.val t 2)
      (sixAt p.val t 3) (sixAt p.val t 4) (sixAt p.val t 5) :=
    (Ball.delta_eq_sq p.property t).symm ▸ hh.2
  let f (z : Fin 6 → ℝ) := Gram.delta (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
  change 1/3000 < f (X l ∘ a)
  rcases he with he | he
  · rw [he]; exact hb
  · rw [he]
    have hflip (z : Fin 6 → ℝ) : f (z ∘ flipSix) = f z := by
      change Gram.delta (z 0) (z 3) (z 4) (z 1) (z 2) (z 5) = _
      unfold f Gram.delta
      ring
    rw [hflip]
    exact hb

namespace Lifts
variable (m : Lifts P U E Γ)

def HasControl (s : m.Exhaustion) : Prop :=
  ∀ n i, ∃ p : (s.level n i).Rep, Ball.Controlled (s.level n i).ball p.val

theorem stages_of_control (s : m.Exhaustion) (hc' : m.HasControl s) (hs : m.Sectors s) :
    ∃ L, m.Stages L := by
  choose p hc using hc'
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
  refine ⟨L,fun e => (hedge e).mono fun _ hn => hn.1,hδ,?_⟩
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

theorem limit_of_control [Countable E] (h7 : Seven P) (s : m.Exhaustion)
    (hc : m.HasControl s) (hs : m.Sectors s) : ∃ l, m.LimitData l := by
  obtain ⟨L,hL⟩ := m.stages_of_control s hc hs
  obtain ⟨l,hl,_⟩ := m.limit_data h7 hL
  exact ⟨l,hl⟩

end Lifts
end CFMP7.Assembly
