import Lean_Code.Proofs.Volume.Recursion

/-! Homogeneous scaling of each recursively defined coefficient. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

variable {T : Type} [Fintype T] (P : Pairing T)
  (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (Y : Edge P → ℝ)

theorem w_smul (z : ℝ) (k : ℕ) (e : Edge P) :
    w P ψ (fun a => z * Y a) k e = w P ψ Y k e * z^k := by
  induction k using Nat.strong_induction_on generalizing e with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [w_succ,w_succ,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      let f := w P ψ Y
      let g := w P ψ (fun a => z * Y a)
      let n (t : Fin i.2.1) := 1 + ((i.2.2 t).1 + (i.2.2 t).2)
      let A (s : SlotAt T) (t : Fin i.2.1) :=
        pull P (fun a => Y a * (f (i.2.2 t).1 a * f (i.2.2 t).2 a)) s.1
      have h := bucket_lt hi
      have he (s : SlotAt T) (t : Fin i.2.1) :
          pull P (fun a => z * Y a * (g (i.2.2 t).1 a * g (i.2.2 t).2 a)) s.1 =
          z^(n t) • A s t := by
        ext j
        simp only [pull,A,g,f,n,Pi.smul_apply,smul_eq_mul,ih _ (h.2 t).1,
          ih _ (h.2 t).2,pow_add,pow_one]
        ring
      have hz : z^(k+1) = z^i.1 * (∏ t, z^(n t)) := by
        rw [← (mem_bucket.mp hi).2,grade,pow_add,Finset.prod_pow_eq_pow_sum]
      unfold term mean
      change g i.1 e * ((∑ s ∈ slots P e, ψ s.2 i.2.1 (fun t =>
        pull P (fun a => z*Y a * (g (i.2.2 t).1 a * g (i.2.2 t).2 a)) s.1)) / _) =
        f i.1 e * ((∑ s ∈ slots P e, ψ s.2 i.2.1 (A s)) / _) * _
      simp_rw [he,ContinuousMultilinearMap.map_smul_univ,smul_eq_mul,← Finset.mul_sum]
      rw [hz,show g i.1 e = f i.1 e * z^i.1 from ih _ h.1 _]
      ring

end CFMPA.Volume.Series
