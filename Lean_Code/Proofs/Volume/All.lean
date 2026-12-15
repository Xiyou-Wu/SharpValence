import Lean_Code.Proofs.Volume.Branch
import Lean_Code.Proofs.Termwise
import Lean_Code.Proofs.Family.Tail
import Lean_Code.Proofs.Hessian.First
import Lean_Code.Proofs.Hessian.Polynomial

/-! R2 Proposition vol:all, 2183–2272. The statement is parametrized by
the scalar value of volume to allow direct specialization after the
geometric normalization of the convex energy. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open Set Filter Topology
open scoped Classical

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

def summand (k : ℕ) :=
  (∑ e, (degree P e : ℝ) * (ell P e)^2 * coeff P k e) / ((k:ℝ)+1)

structure Expansion (L : Edge P → ℝ) (v V C : ℝ) : Prop where
  polynomial : ∀ k e, ∃ p : MvPolynomial (Edge P) ℝ, p.IsHomogeneous k ∧
    ∀ Z, MvPolynomial.eval Z p = w P Hessian.ψ Z k e
  zero : ∀ e, coeff P 0 e = 1
  first : ∀ e, coeff P 1 e = correction P (ell P) e
  quartic : -(1/8)*(∑ e, (degree P e : ℝ) * (ell P e)^2 * coeff P 1 e) =
      ∑ t, Q (pull P (ell P) t)
  max_bound : ∀ k e, |coeff P k e| ≤ (C * ‖input P‖)^k
  mass_bound : ∀ k, (∑ e, (degree P e : ℝ) * (ell P e)^2 * |coeff P k e|) ≤
      C^k * ∑ e, (degree P e : ℝ) * ((ell P e)^2)^(k+1)
  length : ∀ e, HasSum (fun k => coeff P k e) (L e / ell P e)
  volume : HasSum (summand P) (4 * (Fintype.card T * v - V))
  tail : ∀ j : ℕ, |V - (Fintype.card T * v - (1/4:ℝ) *
      ∑ k ∈ Finset.range (j+1), summand P k)| ≤
      C^(j+1) * (2*π)^(2*j+4) / 3 * ∑ e, 1/(degree P e : ℝ)^(2*j+3)

theorem Expansion.length_abs {L : Edge P → ℝ} {v V C : ℝ} (h : Expansion P L v V C) (e) :
    Summable (fun k => |coeff P k e|) := (h.length e).summable.abs

theorem Expansion.volume_abs {L : Edge P → ℝ} {v V C : ℝ} (h : Expansion P L v V C) :
    Summable (fun k => |summand P k|) := h.volume.summable.abs

theorem Expansion.volume_eq {L : Edge P → ℝ} {v V C : ℝ} (h : Expansion P L v V C) :
    V = Fintype.card T * v - (1/4:ℝ) * ∑' k, summand P k := by
  rw [h.volume.tsum_eq]
  ring

set_option maxHeartbeats 600000 in
theorem all_orders :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (R : Pairing U) [Fintype (Edge R)],
    (∀ e, M ≤ (degree R e : ℝ)) → ∀ L, Equations R L → ∀ v : ℝ,
      Expansion R L v (energy R (cov (2*v)) L / 2) C := by
  obtain ⟨D,δ,hD,hd,_,hψ,_,hc⟩ := Hessian.ψ_radius
  obtain ⟨C,hC,hb⟩ := coefficient hD hψ
  obtain ⟨r,hr,ho⟩ := realizes_small
  let a := min (r/2) (min (Real.sqrt (δ/4)) (Real.sqrt (1/4/C)))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨2*π/a,C,by positivity,hC,?_⟩
  intro U inst R inst' hg L hL v
  have he (e) : ell R e ≤ a := by
    rw [ell,div_le_iff₀ (deg_pos R e),mul_comm a]
    exact (div_le_iff₀ ha).mp (hg e)
  have hl (e) : ell R e ≤ r/2 := (he e).trans (min_le_left _ _)
  have hy (e) : input R e ≤ δ/4 := by
    have h := (he e).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (pow_le_pow_left₀ (ell_pos R e).le h 2).trans (Real.sq_sqrt (by positivity)).le
  have hu (e) : C * input R e ≤ 1/4 := by
    rw [mul_comm,← le_div_iff₀ hC]
    have h := (he e).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (pow_le_pow_left₀ (ell_pos R e).le h 2).trans (Real.sq_sqrt (by positivity)).le
  have hc' : Cauchy Hessian.ψ δ := fun i u h1 h2 => (hc i u h1 h2).1
  have hs (t) (ht : t ∈ Ioc (0:ℝ) 1) :=
    ray_solves R hd hc' ho hy hl ht (tiny R hC hb hu ⟨ht.1.le,ht.2⟩)
  have hs1 := hs 1 ⟨zero_lt_one,le_rfl⟩
  have h1 : ray R 1 = L := by
    refine unique_of_strict R local_strict hs1.1 hL.1 hs1.2.2 fun e => ?_
    exact (hs1.2.1 e).trans ((mul_one _).trans (hL.2 e).symm)
  have hz : argument R 1 = input R := by ext; simp [argument,input]
  have hsmall := tiny R hC hb hu (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [hz] at hsmall
  have H := CFMPA.Series.integrated R (coeff R) (ray R) hsmall
    (fun t _ => ray_sum R t) v (fun t ht => ⟨(hs t ht).1,(hs t ht).2.1⟩)
  rw [h1] at H
  have hcoef := hb R (input R) (fun e => sq_nonneg _)
  refine ⟨w_polynomial R Hessian.ψ,w_zero R Hessian.ψ (input R),w_first R (ell R),
    w_first_total R (ell R),fun k => (hcoef k).1,fun k => (hcoef k).2,?_,H,
    tail_estimate R (coeff R) C v L H (fun k => (hcoef k).2) hC hu⟩
  intro e
  have hh : L e / ell R e = W R Hessian.ψ (input R) e := by
    rw [← h1,ray,hz,one_mul,mul_comm,mul_div_cancel_right₀ _ (ell_pos R e).ne']
  rw [hh]
  exact hsmall.sums e

end CFMPA.Volume.Series
