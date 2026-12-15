import Lean_Code.Proofs.Local.PairingIso
import Lean_Code.Proofs.Family.WeakBuild
import Lean_Code.Proofs.Cover.Converse
import Lean_Code.Interfaces.Ends

/-! R2 cor:canonical and its immediate consequence, lines 2784–2805.
Each of the connected triangulations may satisfy either of the two criteria.
Their hyperbolic structures and canonical decompositions are constructed. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Descent.Rigidity
open CFMPA.Volume CFMPA.Descent
variable {T U : Type} [Fintype T] [Nonempty T] [Fintype U] [Nonempty U]
  {P : Pairing T} {Q : Pairing U}

def Criteria (P : Pairing T) := Orientable P ∧
  ((∀ e, 9 ≤ degree P e) ∨ ∃ f : Edge P ≃ Bool, Two.Sparse P f ∧ 7 ≤ degree P (f.symm true) ∧
    degree P (f.symm true) < degree P (f.symm false))

omit [Nonempty T] in
theorem Criteria.seven (h : Criteria P) : Seven P := by
  intro e
  rcases h.2 with hd | ⟨f,_,hl,hlt⟩
  · exact (show 7 ≤ 9 by decide).trans (hd e)
  obtain ⟨b,rfl⟩ := f.symm.surjective e
  cases b
  · exact hl.trans hlt.le
  · exact hl

theorem Criteria.canonical (h : Criteria P) {L : Edge P → ℝ} (g : Geometry P L) :
    Canonical P L := by
  rcases h.2 with hd | ⟨f,hs,hl,hlt⟩
  · exact nine P h.1 ((Review.noReturn_iff_coherent P).mpr
      ((Cover.noFlip_iff_coherent P).mp (Cover.noFlip_of_orientable P h.1))) hd g
  exact two P h.1 f hs hl hlt g

def HasModel (P : Pairing T) := ∃ (A : T → Realization.Gram) (c : Compatible P A)
    (d : MetricSpace (Glued c)), Nonempty (Model c d)

theorem Criteria.model (h : Criteria P) (conn : FaceConnected P) : HasModel P := by
  obtain ⟨L,geo⟩ := orientable_exists P h.1 h.seven
  have hc := h.canonical geo
  obtain ⟨s,_,d,_,lp,_⟩ := geo.2
  obtain ⟨R,σ,he⟩ := h.1
  let r : Relabel P (Glue.pairing R) := ⟨σ,he⟩
  let b := Classical.arbitrary T
  have onto := Family.Weak.base_onto P conn r b
  exact ⟨_,gramOf_compatible (edgeMap P) _ s.pos,d,
    Family.Lift.model r onto hc s.pos d lp⟩

theorem corollary (h : Criteria P) (k : Criteria Q)
    (connectedP : PreconnectedSpace (FixedCore P)) (connectedQ : PreconnectedSpace (FixedCore Q)) :
    Nonempty (FixedCore P ≃ₜ FixedCore Q) ↔ Nonempty (PairingIso P Q) := by
  obtain ⟨_,_,_,⟨M⟩⟩ := h.model ((PathMetric.core_preconnected_iff P).mp connectedP)
  obtain ⟨_,_,_,⟨N⟩⟩ := k.model ((PathMetric.core_preconnected_iff Q).mp connectedQ)
  exact models_iff M N

end CFMPA.Kojima
