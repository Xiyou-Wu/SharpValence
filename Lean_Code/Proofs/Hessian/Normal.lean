import Lean_Code.Proofs.Hessian.Matrices

/-! Angles as entries of the normalized inverse and their first variation. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global

theorem angle_dualGram (x : Six) (hx : x ∈ domain) (i j : Fin 4) (hne : i ≠ j) :
    dualGram x i j = -cos (angle x (oppSlot i j)) * √(dualGram x i i * dualGram x j j) := by
  let k := oppSlot i j
  have hd := discr_pos x hx
  have h : arccos (numerator x k / √(denom x k)) ∈ Ioo 0 π := hx.2 k
  have hc : cos (angle x k) = numerator x k / √(denom x k) :=
    cos_arccos (arccos_lt_pi.mp h.2).le (arccos_pos.mp h.1).le
  have hm (p q : Fin 6) : 0 < Gram.face (picks x k 0) (picks x k p) (picks x k q) :=
    Gram.face_pos (ch_ge _) (ch_ge _) (ch_ge _)
  have he : 0 < denom x k := mul_pos (hm 1 3) (hm 2 4)
  rw [dual_cofactor,dual_cofactor,dual_cofactor,div_mul_div_comm,neg_mul_neg,
    cofactor_denominator x i j hne,cofactor_numerator x i j hne, ← sq,
    Real.sqrt_div he.le,Real.sqrt_sq hd.le,hc]
  field_simp
  rfl

private theorem normalize {f g h a : ℝ → ℝ} {F G H A : ℝ}
    (hf : HasDerivAt f F 0) (hg : HasDerivAt g G 0)
    (hh : HasDerivAt h H 0) (ha : HasDerivAt a A 0)
    (pf : 0 < f 0) (pg : 0 < g 0) (pa : a 0 ∈ Ioo 0 π)
    (he : ∀ᶠ t in 𝓝 0, h t = -cos (a t) * √(f t * g t)) :
    H - h 0 / 2 * (F / f 0 + G / g 0) = √(f 0 * g 0 - h 0 ^ 2) * A := by
  have pp := mul_pos pf pg
  have ps := sqrt_pos.2 pp
  have hv := hh.unique ((ha.cos.neg.mul ((hf.mul hg).sqrt pp.ne')).congr_of_eventuallyEq he)
  have eh : h 0 = -cos (a 0) * √(f 0 * g 0) := he.self_of_nhds
  have es : √(f 0 * g 0 - h 0 ^ 2) = sin (a 0) * √(f 0 * g 0) := by
    have hs := sin_pos_of_pos_of_lt_pi pa.1 pa.2
    rw [eh,mul_pow,neg_sq,sq_sqrt pp.le]
    rw [show f 0 * g 0 - cos (a 0) ^ 2 * (f 0 * g 0) =
      sin (a 0)^2 * (f 0 * g 0) by rw [Real.sin_sq]; ring]
    rw [sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  have es' : (F * g 0 + f 0 * G) / (2 * √(f 0 * g 0)) =
      √(f 0 * g 0) / 2 * (F / f 0 + G / g 0) := by
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  simp only [Pi.mul_apply,Pi.neg_apply] at hv
  rw [es,hv,eh,es']
  ring

theorem dual_deriv (x : Six) (hx : x ∈ domain) (v : Six) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => dualGram (x + t • v) i j) (dualD x v i j) 0 :=
  (dualGram_diff x hx i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x v) (by simp)

theorem deriv_dualGram (x : Six) (hx : x ∈ domain) (v : Six) (i j : Fin 4) (hne : i ≠ j) :
    let H := dualGram x
    let dH := dualD x v
    dH i j - H i j / 2 * (dH i i / H i i + dH j j / H j j) =
      √(H i i * H j j - H i j ^ 2) * fderiv ℝ angle x v (oppSlot i j) := by
  have ha : HasDerivAt (fun t : ℝ => angle (x + t • v) (oppSlot i j))
      (fderiv ℝ angle x v (oppSlot i j)) 0 := hasDerivAt_pi.mp
    ((block_diff x hx.2).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x v) (by simp)) _
  have ht : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ domain :=
    (line_deriv x v).continuousAt.eventually (open_domain.eventually_mem (by simpa using hx))
  simpa only [zero_smul,add_zero] using normalize (dual_deriv x hx v i i)
    (dual_deriv x hx v j j) (dual_deriv x hx v i j) ha
    (by simpa using dualGram_diag_pos x hx i) (by simpa using dualGram_diag_pos x hx j)
    (by simpa using hx.2 (oppSlot i j)) (ht.mono fun t h => angle_dualGram _ h i j hne)

end CFMPA.Hessian
