import Lean_Code.Proofs.Volume.Positive
import Lean_Code.Proofs.Volume.Expansion
import Lean_Code.Proofs.Global.Normalization

/-! R2, results for any volume functional satisfying the Schläfli
differential and the regular-octahedral limit. -/
noncomputable section
namespace CFMPA.Volume
open Real Set Filter Topology CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Local CFMPA.Global

def regVol (V : Six → ℝ) (t : ℝ) := V (Hessian.invLength (diag t))

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

theorem regular_normalized (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ Hessian.domain, HasFDerivAt V (schlafli x) x)
    (hl : Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2*π/7) :
    regular (F v) t = regVol V t := by
  have hp : Pos7 (diag t) := fun _ => ⟨ht,ht'⟩
  obtain ⟨hx,he,hu⟩ := legendre_value v (diag t) hp
  have hm : Hessian.invLength (diag t) ∈ Hessian.domain := by
    refine ⟨hx,?_⟩
    rw [he]
    exact fun _ => ⟨ht,by change t < π; linarith [pi_pos]⟩
  unfold regular regVol
  rw [← hu,normalized_unique v V hd hl hm]
  simp only [dualValue,evalAngle,he,obj]

theorem qua_normalized (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ Hessian.domain, HasFDerivAt V (schlafli x) x)
    (hl : Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v))
    (conn : FaceConnected P) (sev : Seven P) {L : Edge P → ℝ} (g : Geometry P L) :
    let gap := (∑ t, V (pull P L t)) - (∑ e, (degree P e : ℝ)*regVol V (ell P e))/6
    (∑ t, D (square P t))/300 ≤ gap ∧
      (gap = (∑ t, D (square P t))/300 ↔ ∀ e k, degree P e = degree P k) := by
  have h := qua_energy P v conn sev g.1 (geometry_equations P g).2
  have hr (e : Edge P) : regular (F v) (ell P e) = regVol V (ell P e) := by
    apply regular_normalized v V hd hl (ell_pos P e)
    obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
    exact (beta_pos7 P sev t i).2
  have he : energy P (cov (2*v)) L / 2 = ∑ t, V (pull P L t) := by
    rw [energy_normalized P v V hd hl g]
    ring
  simpa only [he,avgReg,hr] using h

theorem volume_normalized :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ (v : ℝ) (V : Six → ℝ), (∀ x ∈ Hessian.domain, HasFDerivAt V (schlafli x) x) →
    Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v) →
    ∀ {U : Type} [Fintype U] (R : Pairing U) [Fintype (Edge R)],
    (∀ e, M ≤ (degree R e : ℝ)) → ∀ L, Geometry R L →
      |(∑ t, V (pull R L t)) -
        (Fintype.card U * v - π^2 * (∑ e, 1/(degree R e : ℝ)) + ∑ t, Q (beta R t))|
        ≤ C * ∑ e, 1/(degree R e : ℝ)^5 := by
  obtain ⟨M,C,hM,hC,h⟩ := volume_expansion
  refine ⟨M,C,hM,hC,?_⟩
  intro v V hd hl U inst R inst' hdeg L g
  have he : energy R (cov (2*v)) L / 2 = ∑ t, V (pull R L t) := by
    rw [energy_normalized R v V hd hl g]
    ring
  rw [← he]
  exact h R hdeg L (geometry_equations R g) v

end CFMPA.Volume
