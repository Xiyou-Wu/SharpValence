import Lean_Code.Proofs.Local.AtlasHull
import Lean_Code.Proofs.Local.PairingIso

/-! R2 §12. Numerical inequalities in terms of actual six-edge extrema.
A criterion for any valence and any given compatible local metric. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel CFMP7.Descent.Rigidity Filter Topology
variable {T U : Type} {P : Pairing T} {Q : Pairing U}

def Largest (P : Pairing T) (L : Edge P → ℝ) (t : T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => Real.cosh (L (read P (t,j))))

def Smallest (P : Pairing T) (L : Edge P → ℝ) (t : T) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => Real.cosh (L (read P (t,j))))

def TiltCriterion (P : Pairing T) (L : Edge P → ℝ) : Prop :=
  ∀ t, 2 * Largest P L t < 1 + 3 * Smallest P L t

theorem TiltCriterion.pairs {L : Edge P → ℝ} (hc : TiltCriterion P L)
    (t : T) (j k : Fin 6) : 2 * Real.cosh (L (read P (t,j))) <
      1 + 3 * Real.cosh (L (read P (t,k))) := by
  let f (i : Fin 6) := Real.cosh (L (read P (t,i)))
  have ha : f j ≤ Largest P L t := Finset.le_sup' f (Finset.mem_univ _)
  have hu : Smallest P L t ≤ f k := Finset.inf'_le f (Finset.mem_univ _)
  change 2 * f j < 1 + 3 * f k
  linarith only [ha,hu,hc t]

variable [Fintype T] [Nonempty T] [Fintype U] [Nonempty U]
    {L : Edge P → ℝ} {M : Edge Q → ℝ}

theorem tilt_atlas (de : DevelopsAtlas) (conn : PreconnectedSpace (FixedCore P))
    (h : Geometry P L) (hc : TiltCriterion P L) :
    ActualCanonical (gramOf_compatible (edgeMap P) (Real.cosh ∘ L)
      (fun e => Local.cosh_gt (h.1 e))) := by
  obtain ⟨cl,_,atls⟩ := h.2
  exact from_atlas de conn _ cl.ordinary atls (positive_lengths P cl.pos hc.pairs)

theorem extremal_models_iff {A : T → Realization.Gram} {B : U → Realization.Gram}
    {c : Compatible P A} {e : Compatible Q B}
    (h : ActualCanonical c) (k : ActualCanonical e) :
    Nonempty (FixedCore P ≃ₜ FixedCore Q) ↔ Nonempty (PairingIso P Q) := by
  obtain ⟨d,_,I,n,p,g,dec⟩ := h
  obtain ⟨d',_,J,m,q,r,dec'⟩ := k
  let S : Model c d := ⟨I,BlockLift c p,n,g.hn,g.tile,BlockLift.base,fun _ => rfl,
    fun j => g.ordinary j.base,g.separate,dec,p,g.projection⟩
  let T' : Model e d' := ⟨J,BlockLift e q,m,r.hn,r.tile,BlockLift.base,fun _ => rfl,
    fun j => r.ordinary j.base,r.separate,dec',q,r.projection⟩
  exact models_iff S T'

end CFMPA.Kojima
