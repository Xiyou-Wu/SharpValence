import Lean_Code.Foundations.Assembly.LocalRoute
import Lean_Code.Foundations.Winding.CutControl
import Lean_Code.Foundations.Winding.MixedCorners

noncomputable section
namespace CFMP7
open Assembly Spec Combinatorics Ball Winding Winding.Radii
open scoped Classical

def Assembly.ShellInputs (s : Level) : Prop :=
  letI := s.finite
  Shellable s.ball ∧ RegularRim s.ball ∧ FanConnected s.ball ∧
  (∃ o ∈ surface s.ball, ∃ r : s.V → ℕ, Canonical s.ball o r) ∧
  Flow.SingleResidual s.ball ∧ Flow.DoubleExceptions s.ball

theorem Assembly.ShellInputs.control {s : Level} (h : ShellInputs s) :
    ∃ p : s.Rep, Controlled s.ball p.val := by
  letI := s.finite
  obtain ⟨sh,hr,hf,⟨o,ho,r,hc⟩,one,two⟩ := h
  obtain ⟨p,hp⟩ := hc.mesh s.ok hr hf ho
  exact ⟨⟨p,hp.representative⟩,Cut.control_shell s.ok sh hp.representative one two⟩

theorem marked_pair_of_shell
    (windows : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
      Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
      ∃ g : Growing r, ∀ n i, ShellInputs (g.w n i).l)
    (ends : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
      Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
      ∀ l, (canonical Q r).up.LimitData l → (canonical Q r).up.PairDevelopment l)

    (rig : Descent.Rigidity.CrossRigidity) (glue : PatchGluing) :
    Spec.Full ∧ Spec.Partial := by
  suffices hh : Spec.Full from ⟨hh,partial_of_full hh⟩
  intro T _ _ P o h7
  obtain ⟨Q,σ,h⟩ := o
  let r : Relabel P (Glue.pairing Q) := ⟨σ,h⟩
  obtain ⟨g,hg⟩ := windows T P h7 Q r
  exact realized_of_control ⟨Q,σ,h⟩ h7 (canonical Q r) g.exhaustion
    (fun n i => (hg n i).control) g.sectors_full (ends T P h7 Q r) rig glue

end CFMP7

