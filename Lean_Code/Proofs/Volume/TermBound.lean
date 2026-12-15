import Lean_Code.Proofs.Volume.SlotBound

/-! R2 2230–2258: degree-by-degree uniform bounds. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} [Fintype (Edge P)] {Y : Edge P → ℝ}
  {ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ}

theorem relax {k : ℕ} {u : Edge P → ℝ} {a b : ℝ} (h : EB P Y k a u) (hab : a ≤ b) :
    EB P Y k b u := by
  obtain ⟨hc,M,hM,hr,ht,hu⟩ := h
  exact ⟨hc.trans hab,M,hM,fun e => (hr e).trans hab,fun e => (ht e).trans
    (mul_le_mul_of_nonneg_right hab (deg_pos P e).le),hu⟩

set_option maxHeartbeats 600000 in
theorem term_bound {D : ℝ} (hD : 0 < D) (hψ : ∀ i j, ‖ψ i j‖ ≤ D^j)
    (hY : ∀ e, 0 ≤ Y e) {u : ℕ → Edge P → ℝ} {b : ℕ → ℝ} {k : ℕ}
    (hu : ∀ n < k, EB P Y n (b n) (u n)) {i : Ix} (hi : i ∈ bucket k) :
    EB P Y k (b i.1 * ((96*D)^i.2.1 * ∏ t, (b (i.2.2 t).1 * b (i.2.2 t).2)))
      (term P ψ Y u i) := by
  have hh := bucket_lt hi
  let j := i.2.1
  let n (t : Fin j) := 1 + ((i.2.2 t).1 + (i.2.2 t).2)
  let d (t : Fin j) := b (i.2.2 t).1 * b (i.2.2 t).2
  let v (t : Fin j) (a : Edge P) := Y a * (u (i.2.2 t).1 a * u (i.2.2 t).2 a)
  have hv (t) : EB P Y (n t) (4*d t) (v t) := by
    have H := Dom.mul (Dom.input hY)
      (Dom.mul (hu _ (hh.2 t).1) (hu _ (hh.2 t).2) hY) hY
    convert H using 1
    unfold d
    ring
  have hp := slot_prod Finset.univ (fun t => 6 * (4*d t)) n
    (fun t s => ‖pull P (v t) s.1‖) hY (fun t _ => slot_lift (hv t) hY)
  let V (s : SlotAt T) : ℝ := ψ s.2 j (fun t => pull P (v t) s.1)
  have hV : SB P Y (∑ t, n t) (D^j * ∏ t, 2 * (6 * (4*d t))) V := by
    refine Dom.mono (Dom.scale hp (pow_nonneg hD.le j)) fun s => ?_
    rw [← Real.norm_eq_abs]
    refine ((ψ s.2 j).le_opNorm _).trans ?_
    exact (mul_le_mul_of_nonneg_right (hψ s.2 j)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans (le_abs_self _)
  have H := Dom.mul (hu _ hh.1) (slot_average hV) hY
  have he : i.1 + (∑ t, n t) = k := (mem_bucket.mp hi).2
  rw [he] at H
  refine relax H ?_
  have hpow : 2 ≤ (2:ℝ)^j := le_self_pow₀ (by norm_num) (mem_bucket.mp hi).1.ne'
  have heq : (∏ t, 2 * (6 * (4*d t))) = 48^j * ∏ t, d t := by
    simp_rw [show ∀ x : ℝ, 2 * (6 * (4*x)) = 48 * x by intro x; ring]
    simp [Finset.prod_mul_distrib]
  rw [heq]
  have hn : 0 ≤ ∏ t, d t := Finset.prod_nonneg fun t _ =>
    mul_nonneg (hu _ (hh.2 t).1).1 (hu _ (hh.2 t).2).1
  have hm := (hu _ hh.1).1
  calc _ = 2 * (b i.1 * (D^j * (48^j * ∏ t, d t))) := by ring
       _ ≤ 2^j * (b i.1 * (D^j * (48^j * ∏ t, d t))) :=
         mul_le_mul_of_nonneg_right hpow (by positivity)
       _ = b i.1 * ((96*D)^j * ∏ t, d t) := by
         rw [show 96 * D = 2 * D * 48 by ring,mul_pow,mul_pow]
         ring

end CFMPA.Volume.Series
