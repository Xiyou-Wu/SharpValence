import Lean_Code.Proofs.AnnulusPair
import Lean_Code.Proofs.Descent.Cylinder
import Lean_Code.Proofs.Local.Separation

/-! R2 6.3. Path weights are split into uncoloured paths and two
portions of weight μ at each perturbed apex. Each path is represented
by its terminal, apex and two radial inequalities. The incoming legs
of coloured paths are included in the uncoloured contributions. -/
noncomputable section
namespace CFMPA.Annulus
open CFMPA.Quant Finset Real
open scoped Classical

variable {J U I B : Type} [Fintype I] [Fintype U] [Fintype J]

/-- Side true runs from the inner circle, false from the outer one.
The values on B below are the masses at all radial disks. For an edge
at an apex we record half a visit to this apex, so the two legs add up
to a single visit. -/
structure Flow (J U I B : Type) [Fintype I] [Fintype U] [Fintype J] where
  endpt : I → Bool → J
  apex : Bool → I → U
  loc : Bool → U → B
  plain : Bool → U → J → ℝ
  μ : ℝ
  hμ : 0 < μ
  pos : ∀ s u j, 0 ≤ plain s u j
  -- Radial throughputs per unit mass, zero outside that side's later vertices.
  incoming : Bool → U → B → ℝ
  outgoing : Bool → U → J → B → ℝ
  ip : ∀ s u v, 0 ≤ incoming s u v
  op : ∀ s u j v, 0 ≤ outgoing s u j v

namespace Flow
variable (F : Flow J U I B)

def count (j : J) : ℝ := ∑ i, ∑ k, if F.endpt i k = j then (1:ℝ) else 0
def mass (s : Bool) (j : J) := (∑ u, F.plain s u j) + F.μ * F.count j
def indicator (s : Bool) (u : U) (v : B) : ℝ := if F.loc s u = v then 1 else 0
def enter (s : Bool) (u : U) (v : B) := F.incoming s u v + F.indicator s u v/2
def leave (s : Bool) (u : U) (j : J) (v : B) := F.outgoing s u j v + F.indicator s u v/2
def b0 (s : Bool) (v : B) := (∑ u, ∑ j, F.plain s u j * (F.enter s u v+F.leave s u j v)) +
  ∑ i, ∑ _k : Bool, F.μ * F.enter s (F.apex s i) v
def bc (s : Bool) (i : I) (k : Bool) (v : B) :=
  F.μ * F.leave s (F.apex s i) (F.endpt i k) v
def lam (γ : ℝ) (r : I → ℝ) (s k : Bool) (i : I) :=
  weight γ (if s = k then r i else - r i)
def coeff (γ : ℝ) (r : I → ℝ) (s : Bool) (v : B) :=
  2*(F.b0 s v + ∑ i, ∑ k, lam γ r s k i * F.bc s i k v)
def w (γ : ℝ) (r : I → ℝ) (v : B) := F.coeff γ r true v + F.coeff γ r false v
def b (v : B) := ∑ s, (F.b0 s v + ∑ i, ∑ k, F.bc s i k v)
def amount (s : Bool) (u : U) :=
  (∑ j, F.plain s u j) + ∑ i, ∑ _k : Bool, if F.apex s i = u then F.μ else 0
end Flow
end CFMPA.Annulus
