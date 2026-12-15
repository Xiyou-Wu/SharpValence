import Lean_Code.Proofs.Global.Moving
import Lean_Code.Proofs.Family.Pairs
import Lean_Code.Proofs.Volume.Regular
import Lean_Code.Proofs.Volume.Loss
import Lean_Code.Proofs.Local.Variance
import Lean_Code.Proofs.Minimum

/-! R2 geometric volume, integrated on the given marked blocks.
The ambient coordinate density agrees with the induced hyperbolic metric
by Density.density_eq. No derivative or normalization assumptions. -/
noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Density CFMPA.Global CFMPA.Volume
open CFMPA.Oct CFMPA.Local Real

variable {T : Type} [Fintype T] (P : Pairing T)
def physical (L : Edge P → ℝ) := ∑ t, blockVolume (pull P L t)
def R := regVol blockVolume

theorem physical_eq {L : Edge P → ℝ} (g : Geometry P L) (h : ∀ i, 1 < (cosh ∘ L) i) :
    physical P L = ∑ t, Density.volume (gramOf (edgeMap P) (cosh ∘ L) h t) :=
  Finset.sum_congr rfl fun t _ => blockVolume_pull P L g.1 h t

variable [Fintype (Edge P)]

theorem normalized {L : Edge P → ℝ} (g : Geometry P L) :
    energy P (cov (2*v8)) L / 2 = physical P L := by
  rw [energy_normalized P v8 blockVolume blockVolume_deriv regular_limit g,physical]
  ring

theorem proposition_two {L : Edge P → ℝ} (g : Geometry P L) :
    (∀ K, Equations P K → K = L) ∧
    IsMinOn (energy P (cov (2*v8))) {K | ∀ e, 0 ≤ K e} L ∧
    energy P (cov (2*v8)) L = 2 * physical P L := by
  obtain ⟨hu,hm⟩ := obstruction P (2*v8) g
  exact ⟨hu,hm,by linarith only [normalized P g]⟩

theorem volume_asymptotic :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (S : Pairing U) [Fintype (Edge S)],
    (∀ e, M ≤ (degree S e : ℝ)) → ∀ L, Geometry S L →
      |physical S L -
        (Fintype.card U * v8 - π^2 * (∑ e, 1/(degree S e : ℝ)) + ∑ t, Q (beta S t))|
        ≤ C * ∑ e, 1/(degree S e : ℝ)^5 := by
  obtain ⟨M,C,hM,hC,h⟩ := volume_normalized
  exact ⟨M,C,hM,hC,h v8 blockVolume blockVolume_deriv regular_limit⟩

theorem quantitative_volume (conn : FaceConnected P) (sev : Seven P)
    {L : Edge P → ℝ} (g : Geometry P L) :
    let gap := physical P L - (∑ e, (degree P e : ℝ)*R (ell P e))/6
    (∑ t, D (square P t))/300 ≤ gap ∧
      (gap = (∑ t, D (square P t))/300 ↔ ∀ e k, degree P e = degree P k) :=
  qua_normalized P v8 blockVolume blockVolume_deriv regular_limit conn sev g

theorem sandwich [Nonempty T] (sev : Seven P) {L : Edge P → ℝ} (g : Geometry P L)
    {e : Edge P} (he : ∀ k, degree P e ≤ degree P k) :
    let V := physical P L
    let A := Fintype.card T * R (ell P e)
    let B := Fintype.card T * R (meanAngle P)
    let C := ∀ j k, degree P j = degree P k
    (A ≤ V ∧ V ≤ B) ∧ (V = A ↔ C) ∧ (V = B ↔ C) := by
  have hh : ell P e ≤ 2*π/7 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast sev e)
  have hm := mean_bounds P sev
  have h := regular_sandwich P v8 sev (geometry_equations P g) he
  rw [normalized P g,regular_normalized v8 blockVolume blockVolume_deriv regular_limit
    (ell_pos P e) hh,regular_normalized v8 blockVolume blockVolume_deriv regular_limit hm.1 hm.2] at h
  exact h

theorem family_volume {n : ℕ} [NeZero n] (w : Family.Word n) {L : Edge (Family.pairing w) → ℝ}
    (g : Geometry (Family.pairing w) L) :
    physical (Family.pairing w) L = Family.V n (Family.weight w) :=
  (Family.V_blocks w g blockVolume_deriv).symm

end CFMPA
