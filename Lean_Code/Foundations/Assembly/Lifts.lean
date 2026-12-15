import Lean_Code.Foundations.Assembly.Atlas
import Lean_Code.Foundations.Geometry.Limit

noncomputable section
namespace CFMP7.Assembly
open Spec Limits Filter
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}

/-- U indexes lifted blocks, E lifted edges. Each step at a lift visits one
particular local slot of the base. No fixed bound on the number of steps. -/
structure Lifts (P : Realization.Pairing T) (U E Γ : Type) where
  block : U → T
  blockOnto : Function.Surjective block
  proj : E → Edge P
  onto : Function.Surjective proj
  slot : U → Fin 6 → E
  reads : ∀ u i, proj (slot u i) = Spec.read P (block u, i)
  order : ∀ e, Fin (degree P (proj e)) ≃ ↥(slots P (proj e))
  visit : ∀ e, Fin (degree P (proj e)) → U
  label : ∀ e i, block (visit e i) = (order e i).val.1
  axial : ∀ e i, slot (visit e i) (order e i).val.2 = e
  act : Γ → E → E
  deck : ∀ g e, proj (act g e) = proj e
  trans : ∀ e e', proj e = proj e' → ∃ g, act g e = e'

def rotate (k : Fin 6) := Slot.perm (Flags.pick k)

theorem rotated_delta (l : E → ℝ) (s : Fin 6 → E) (k : Fin 6) :
    Δ l (s ∘ rotate k) = Δ l s := by
  fin_cases k
  · change Gram.delta (X l (s 0)) (X l (s 1)) (X l (s 2)) (X l (s 3)) (X l (s 4)) (X l (s 5)) = Gram.delta (X l (s 0)) (X l (s 1)) (X l (s 2)) (X l (s 3)) (X l (s 4)) (X l (s 5))
    unfold Gram.delta
    ring
  · change Gram.delta (X l (s 1)) (X l (s 2)) (X l (s 0)) (X l (s 5)) (X l (s 3)) (X l (s 4)) = Gram.delta (X l (s 0)) (X l (s 1)) (X l (s 2)) (X l (s 3)) (X l (s 4)) (X l (s 5))
    unfold Gram.delta
    ring
  · change Gram.delta (X l (s 2)) (X l (s 0)) (X l (s 1)) (X l (s 4)) (X l (s 5)) (X l (s 3)) = Gram.delta (X l (s 0)) (X l (s 1)) (X l (s 2)) (X l (s 3)) (X l (s 4)) (X l (s 5))
    unfold Gram.delta
    ring
  · change Gram.delta (X l (s 3)) (X l (s 0)) (X l (s 4)) (X l (s 1)) (X l (s 5)) (X l (s 2)) = Gram.delta (X l (s 0)) (X l (s 1)) (X l (s 2)) (X l (s 3)) (X l (s 4)) (X l (s 5))
    unfold Gram.delta
    ring
  · change Gram.delta (X l (s 4)) (X l (s 3)) (X l (s 0)) (X l (s 5)) (X l (s 2)) (X l (s 1)) = Gram.delta (X l (s 0)) (X l (s 1)) (X l (s 2)) (X l (s 3)) (X l (s 4)) (X l (s 5))
    unfold Gram.delta
    ring
  · change Gram.delta (X l (s 5)) (X l (s 1)) (X l (s 3)) (X l (s 2)) (X l (s 4)) (X l (s 0)) = Gram.delta (X l (s 0)) (X l (s 1)) (X l (s 2)) (X l (s 3)) (X l (s 4)) (X l (s 5))
    unfold Gram.delta
    ring

namespace Lifts
variable (m : Lifts P U E Γ)

def deg (e : E) := degree P (m.proj e)
def walk (e : E) (i : Fin (m.deg e)) : Fin 6 → E :=
  m.slot (m.visit e i) ∘ rotate (m.order e i).val.2

theorem walk_first (e : E) (i : Fin (m.deg e)) : m.walk e i 0 = e := by
  have h : ∀ k, rotate k 0 = k := by decide
  unfold walk
  rw [Function.comp_apply, h, m.axial]

theorem walk_proj (e : E) (i : Fin (m.deg e)) (k : Fin 6) :
    m.proj (m.walk e i k) = Spec.read P ((m.order e i).val.1, rotate (m.order e i).val.2 k) := by
  unfold walk
  rw [Function.comp_apply, m.reads, m.label]

def LimitData (l : E → ℝ) : Prop :=
  (∀ e, 0 < l e ∧ l e ≤ 4) ∧ (∀ e, 1 < X l e) ∧
  (∀ u, 1/3000 ≤ Δ l (m.slot u)) ∧ (∀ e, ∑ i, θ l (m.walk e i) = 2*Real.pi)

structure Stages (L : ℕ → E → ℝ) : Prop where
  range : ∀ e, ∀ᶠ n in atTop, 0 ≤ L n e ∧ L n e < 4
  delta : ∀ u, ∀ᶠ n in atTop, 1/3000 < Δ (L n) (m.slot u)
  turns : ∀ e, ∀ᶠ n in atTop, ∑ i, θ (L n) (m.walk e i) = 2 * Real.pi

theorem lower_bound (h7 : Seven P) {L : ℕ → E → ℝ} (s : m.Stages L) (e : E) :
    ∀ᶠ n in atTop, Gram.degreeFloor (m.deg e) ≤ L n e ∧ L n e < 4 := by
  have hδ : ∀ᶠ n in atTop, ∀ i, 1/3000 < Δ (L n) (m.slot (m.visit e i)) :=
    Filter.eventually_all.mpr fun i => s.delta _
  have hx : ∀ᶠ n in atTop, ∀ i j, 0 ≤ L n (m.walk e i j) ∧ L n (m.walk e i j) < 4 :=
    Filter.eventually_all.mpr fun _ => Filter.eventually_all.mpr fun _ => s.range _
  filter_upwards [s.range e, s.turns e, hδ, hx] with n hn ht hd hu
  refine ⟨Gram.length_floor (h7 (m.proj e)) le_rfl _ ht hn.1 hn.2.le ?_, hn.2⟩
  intro i
  have H (j) : X (L n) (m.walk e i j) ∈ Set.Icc (1:ℝ) 32 :=
    ⟨Gram.cosh_ge_one _, (Gram.cosh_upper (hu i j).1 (hu i j).2.le).le⟩
  have Hδ : 0 ≤ Δ (L n) (m.walk e i) := by
    unfold walk
    rw [rotated_delta]
    exact le_trans (by norm_num) (hd i).le
  refine ⟨_,_,_,_,_, H 1,H 2,H 3,H 4,H 5, ?_, ?_⟩
  · unfold Δ at Hδ
    rw [m.walk_first] at Hδ
    exact Hδ
  · unfold θ
    rw [m.walk_first]
    rfl

theorem limit_data [Countable E] (h7 : Seven P) {L : ℕ → E → ℝ} (s : m.Stages L) :
    ∃ l, m.LimitData l ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (L ∘ φ) atTop (nhds l) := by
  obtain ⟨l,hl,hx,hd,ht,hφ⟩ := ordinary_limit L m.slot m.deg m.walk
    (fun e => Gram.degreeFloor (m.deg e)) (fun e => Gram.degreeFloor_pos (h7 _))
    (m.lower_bound h7 s) s.delta s.turns
  exact ⟨l,⟨hl,hx,hd,ht⟩,hφ⟩

end Lifts
end CFMP7.Assembly


