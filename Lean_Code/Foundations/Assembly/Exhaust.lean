import Lean_Code.Foundations.Assembly.Descent
import Lean_Code.Foundations.Assembly.Sources
import Lean_Code.Foundations.Winding.Sectors

noncomputable section
namespace CFMP7.Assembly
open Spec Limits Filter
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}

/-- A finite level of one connected component. -/
structure Level where
  V : Type
  finite : Fintype V
  ball : Ball.Complex V
  ok : @Ball.Qualified V finite ball

def Level.Rep (s : Level) := {p : s.V → Ball.V3 // Ball.Representative s.ball p}

theorem Level.nonempty (s : Level) (pack : Ball.Packing) : Nonempty s.Rep :=
  letI := s.finite
  (pack s.V s.ball s.ok).elim fun p h => ⟨⟨p,h⟩⟩

def sixAt {V : Type} (p : V → Ball.V3) (t : Ball.Tet V) (i : Fin 6) : ℝ :=
  Ball.X p (t (Slot.endpoints i).1) (t (Slot.endpoints i).2)

/-- A positive ordering can be the base ordering or have vertices 0,1 interchanged. -/
def flipSix (i : Fin 6) : Fin 6 := ![0,3,4,1,2,5] i

def InLevel (s : Level) (p : s.Rep) (v : Fin 6 → ℝ) :=
  ∃ t ∈ s.ball.blocks, v = sixAt p.val t ∨ v = sixAt p.val t ∘ flipSix

theorem inLevel_delta (s : Level) (p : s.Rep) {l : E → ℝ} {a : Fin 6 → E}
    (h : InLevel s p (X l ∘ a)) (src : Ball.SourceTheorem) :
    1/3000 < Δ l a := by
  letI := s.finite
  obtain ⟨t,ht,he⟩ := h
  have hh := (Ball.controlled_of_sources p.property (src s.V s.ball s.ok _ p.property)).2.1 t ht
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

/-- Different components can be exhausted independently. At a finite stage
only edges already present in its component require an actual length. -/
structure Exhaustion (m : Lifts P U E Γ) where
  I : Type
  level : ℕ → I → Level
  lengths : ∀ n, (∀ i, (level n i).Rep) → E → ℝ
  inner : ∀ e, ∀ᶠ n in atTop, ∀ p, ∃ (i : I) (x y : (level n i).V),
    Ball.inner (level n i).ball x y ∧
    lengths n p e = Hyperbolic.invCosh (Ball.X (p i).val x y)
  readout : ∀ u, ∀ᶠ n in atTop, ∀ p, ∃ i,
    InLevel (level n i) (p i) (X (lengths n p) ∘ m.slot u)

def Sectors (s : m.Exhaustion) : Prop :=
  ∀ e, ∀ᶠ n in atTop, ∀ p,
    (∀ i, ∀ t ∈ (s.level n i).ball.blocks, 0 < Ball.A (p i).val t) →
    let angles := fun j => θ (s.lengths n p) (m.walk e j)
    Winding.SectorInjective angles ∧ ((∑ j, angles j : ℝ) : Real.Angle) = 0

theorem stages_of_exhaustion (s : m.Exhaustion) (pack : Ball.Packing)
    (src : Ball.SourceTheorem) (hs : m.Sectors s) : ∃ L, m.Stages L := by
  let p := fun n i => ((s.level n i).nonempty pack).some
  let L := fun n => s.lengths n (p n)
  have hc (n i) : Ball.Controlled (s.level n i).ball (p n i).val := by
    letI := (s.level n i).finite
    exact Ball.controlled_of_sources (p n i).property
      (src _ _ (s.level n i).ok _ (p n i).property)
  have hδ (u) : ∀ᶠ n in atTop, 1/3000 < Δ (L n) (m.slot u) := by
    filter_upwards [s.readout u] with n hn
    obtain ⟨i,hi⟩ := hn (p n)
    exact inLevel_delta (s.level n i) (p n i) hi src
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

end Lifts
end CFMP7.Assembly
