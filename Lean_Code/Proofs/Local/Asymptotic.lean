import Lean_Code.MainTheorem
import Lean_Code.Proofs.Hessian.Correction
import Lean_Code.Proofs.Local.Contract
import Lean_Code.Proofs.Local.Invert

/-! R2 Theorem 1.3, equation (asym). The proof of the asymptotic part
does not require the annulus estimates. The constants are chosen before
the tetrahedron type, the pairing or any bounds on degrees. -/
noncomputable section
namespace CFMPA.Local
open CFMPA.Global CFMP7 CFMP7.Spec CFMP7.Realization Real
open Set Filter Topology Metric

theorem small_ordinary :
    ∃ r : ℝ, 0 < r ∧ ∀ L : Six, (∀ i, 0 < L i) → (∀ i, L i ≤ r) →
      ∀ i, angle L i ∈ Ioo 0 π := by
  let f : Six → ℝ := fun L => disc (Real.cosh ∘ L)
  have hc : Continuous f := by unfold f disc Gram.delta; fun_prop
  have he : ∀ᶠ L in 𝓝 (0 : Six), 0 < f L :=
    continuousAt_const.eventually_lt hc.continuousAt (by norm_num [f,disc,Gram.delta])
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨r,hr,fun L hp hl i => (angle_iff_disc hp i).mpr (h ?_)⟩
  rw [mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr.le).mpr fun j => by
    rw [Real.norm_eq_abs,abs_of_pos (hp j)]
    exact hl j

/-- Uniform upper control at sufficiently large valence, obtained from
the contraction solution and strict rigidity rather than the turn bounds. -/
theorem high_valence_lengths :
    ∃ M : ℝ, 0 < M ∧ ∀ {T : Type} [Fintype T] (P : Pairing T),
      (∀ e, M ≤ (degree P e : ℝ)) → ∀ L, Equations P L →
      ∀ e, L e ≤ 2 * ell P e := by
  obtain ⟨r,d,hr,ha,hz,hd⟩ := small_defect
  obtain ⟨s,hs,ho⟩ := small_ordinary
  refine ⟨4*π / min r s, by positivity, ?_⟩
  intro T inst P hdeg L he
  have hb (e) : ell P e ≤ min r s / 2 := by
    have hh := (div_le_iff₀ (by positivity : 0 < min r s)).mp (hdeg e)
    rw [ell, div_le_iff₀ (deg_pos P e)]
    linarith
  obtain ⟨K,hp,hk,ht⟩ := contract_solution P hr ha hz hd
    (fun e => (hb e).trans (by linarith [min_le_left r s]))
  have hko (u : SlotAt T) : dihedral P (Real.cosh ∘ K) u ∈ Ioo 0 π := by
    have hl (e) : K e ≤ s := by linarith [hk e,hb e,min_le_right r s]
    exact ho (pull P K u.1) (fun _ => hp _) (fun _ => hl _) u.2
  have eq := unique_of_strict P local_strict hp he.1 hko (fun e => (ht e).trans (he.2 e).symm)
  exact eq ▸ hk

/-- R2 §8, (asym). Any positive solution works. A real lower bound m for
all valences can in particular be taken to be the actual minimum. -/
theorem asymptotic :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
      ∀ {T : Type} [Fintype T] (P : Pairing T) (m : ℝ),
      M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) →
      ∀ L, Equations P L → ∀ e,
        |L e / ell P e - (1 + correction P (ell P) e)| ≤ C / m^4 := by
  obtain ⟨M,hM,hhi⟩ := high_valence_lengths
  obtain ⟨ρ,C,hρ,hC,h⟩ := uniform_radius CFMPA.Hessian.local_expansion
  refine ⟨max M (4*π/ρ), C*(4*π)^4, by positivity, by positivity, ?_⟩
  intro T inst P m hm hdeg L he e
  have hMm := (max_le_iff.mp hm).1
  have hm' := hM.trans_le hMm
  have hr : 4*π/m ≤ ρ := by
    rw [div_le_iff₀ hm', mul_comm ρ m]
    exact (div_le_iff₀ hρ).mp (max_le_iff.mp hm).2
  have hk := hhi P (fun i => hMm.trans (hdeg i)) L he
  have hl (i) : L i ≤ 4*π/m := by
    refine (hk i).trans ?_
    rw [ell,← mul_div_assoc,show 2*(2*π) = 4*π by ring]
    exact div_le_div_of_nonneg_left (by positivity) hm' (hdeg i)
  apply (h P L _ (by positivity) hr he.1 hl he.2 e).trans_eq
  rw [div_pow,mul_div_assoc]

end CFMPA.Local
