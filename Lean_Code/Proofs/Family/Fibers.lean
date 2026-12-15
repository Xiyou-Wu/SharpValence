import Lean_Code.Proofs.Local.Classification
import Lean_Code.Proofs.Physical

/-! R2 Theorem 1.5. Take all sizes, all words and all realizations
with their intrinsic metrics, before restricting to a volume fiber.
Use the actual block integrals to define this restriction. -/
noncomputable section
namespace CFMPA.Family
open CFMPA.Kojima CFMP7 CFMP7.Spec
open scoped Classical

structure Entry where
  size : ℕ
  two : 2 ≤ size
  word : Word size
  space : letI : NeZero size := ⟨by omega⟩
          WordSpace word

instance entry_ne (a : Entry) : NeZero a.size := ⟨by have := a.two; omega⟩

abbrev Entry.M (a : Entry) : WordSpace a.word := a.space
def Entry.volume (a : Entry) : ℝ := physical (pairing a.word) a.M.L
def Entry.order (a : Entry) : ℕ := Nat.card (a.M.Space ≃ᵢ a.M.Space)
abbrev Fiber (v : ℝ) := {a : Entry // a.volume = v}

def isoSetoid (v : ℝ) : Setoid (Fiber v) where
  r a b := Nonempty (a.val.M.Space ≃ᵢ b.val.M.Space)
  iseqv := ⟨fun _ => ⟨IsometryEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev IsometryTypes (v : ℝ) := Quotient (isoSetoid v)

def isomOrder {v : ℝ} : IsometryTypes v → ℕ :=
  Quotient.lift (fun a : Fiber v => a.val.order) (by
    rintro a b ⟨e⟩
    exact Nat.card_congr
      (show (a.val.M.Space ≃ᵢ a.val.M.Space) ≃ (b.val.M.Space ≃ᵢ b.val.M.Space) from
        ⟨fun h => (e.symm.trans h).trans e,fun h => (e.trans h).trans e.symm,
          fun h => by ext; simp, fun h => by ext; simp⟩))

variable {n : ℕ} [NeZero n] {j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n)

def put (hn : 2 ≤ n) (w : Weighted n j) (M : WordSpace w.val) : Fiber (V n j) :=
  ⟨⟨n,hn,w.val,M⟩,(family_volume w.val M.geo).trans (congrArg (V n) w.property)⟩

include hn hj in
theorem all_entries (a : Fiber (V n j)) :
    ∃ (w : Weighted n j) (M : WordSpace w.val), put hn w M = a := by
  obtain ⟨a,h⟩ := a
  have E := (V_eq_iff a.two (weight_le a.word) hn hj).mp
    ((family_volume a.word a.M.geo).symm.trans h)
  obtain ⟨m,hm,w,M⟩ := a
  obtain ⟨eq,hj'⟩ := E
  change m = n at eq
  subst m
  exact ⟨⟨w,hj'⟩,M,rfl⟩

def selected (hn : 2 ≤ n) (w : Weighted n j) : WordSpace w.val :=
  Classical.choice (WordSpace.exists_space w.val hn)

def send (hn : 2 ≤ n) (w : Weighted n j) : IsometryTypes (V n j) :=
  Quotient.mk _ (put hn w (selected hn w))

include hn in
theorem send_iff (a b : Weighted n j) : send hn a = send hn b ↔ classOf a = classOf b := by
  rw [class_eq_iff hn,iso_iff_shift hn]
  exact Quotient.eq.trans ((selected hn a).isometry_iff (selected hn b) hn)

def classMap (hn : 2 ≤ n) : Classes n j → IsometryTypes (V n j) :=
  Quotient.lift (send hn) (fun a b h => (send_iff hn a b).mpr (Quotient.sound h))

include hn hj in
theorem class_bijective : Function.Bijective (classMap (j := j) hn) := by
  constructor
  · intro x y he
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact (send_iff hn a b).mp he
  · intro z
    induction z using Quotient.inductionOn with
    | _ a =>
      obtain ⟨w,M,rfl⟩ := all_entries hn hj a
      exact ⟨classOf w,Quotient.sound (show Nonempty ((selected hn w).Space ≃ᵢ M.Space) from
        ((selected hn w).isometry_iff M hn).mpr ⟨0,fun i => by simp⟩)⟩

def classesEquiv (hn : 2 ≤ n) (hj : j ≤ n) : Classes n j ≃ IsometryTypes (V n j) :=
  Equiv.ofBijective _ (class_bijective hn hj)

include hn hj in
theorem isomOrder_eq (c : Classes n j) : isomOrder (classesEquiv hn hj c) = classOrder c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    exact Nat.card_congr ((selected hn w).automorphisms hn).toEquiv |>.trans (autOrder_iso hn w)

end CFMPA.Family
