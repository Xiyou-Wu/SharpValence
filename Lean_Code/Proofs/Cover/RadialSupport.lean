import Lean_Code.Proofs.Cover.RadialTicket

/-! R2 §6. Restrict the annulus to disks actually used by either
radial walk. Route specifies conditioning on a first-layer leg. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)

def Support := {v : V // ∃ s : Bool, a.flow.b (side s) v ≠ 0}

def Route (s : Bool) (x y : V) (b : Support a → ℝ) :=
  ∃ S : Finset (X 1), 0 < (∑ z ∈ S, side s 1 z) ∧
    (∀ z ∈ S, a.flow.src 1 z = x ∧ a.flow.dst 1 z = y) ∧
    ∀ c : a.flow.Mass, a.flow.Good c 1 →
      (∀ z, c 1 z = if z ∈ S then side s 1 z / (∑ z ∈ S, side s 1 z) else 0) →
      ∀ v : Support a, b v = a.flow.after 1 c v.val

end CFMPA.Radial
