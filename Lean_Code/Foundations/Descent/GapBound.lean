import Lean_Code.Foundations.Descent.FormGap

namespace CFMP7.Descent.Rigidity
open CFMP7.Realization CFMP7.Kernel CFMP7.Frame
noncomputable section

namespace GapCompact

theorem gap_eq (A : Realization.Gram) (x u : Vec) :
    gap (slots A,x,u) = formGap A x u := by simp [gap,formGap,bil_eq]

theorem domain_mem {b : ℝ} {A : Realization.Gram} {x u : Vec}
    (h : slots A ∈ shapeSet b) (hx : Block A x) (hu : mass u = 0)
    (hn : ‖u‖ = 1) : (slots A,x,u) ∈ domain b := by
  have up (i : Idx) : x i ≤ 1 := by
    rw [← hx.total]
    exact Finset.single_le_sum (f := x) (fun _ _ => hx.nonneg _) (Finset.mem_univ _)
  refine ⟨⟨h,⟨hx.nonneg,up⟩,by simpa [Metric.mem_sphere] using hn⟩,
    ⟨hx.total,hu⟩,Set.mem_iInter.mpr ?_⟩
  intro i
  have he : mat (slots A) = A.g := (matrix_entries A).symm
  change ∑ j, x j * mat (slots A) i j ≤ 0
  rw [he]
  exact hx.cut i

theorem gap_uniform {b : ℝ} (hb : 1 < b) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ z ∈ domain b, r ≤ gap z ∧ gap z ≤ R := by
  by_cases ne : (domain b).Nonempty
  · have pos (z) (hz : z ∈ domain b) : 0 < gap z := by
      obtain ⟨A,he,h,hx⟩ := data hb hz
      have hh := formGap_pos h hx hz.2.1.2
        (show ‖z.2.2‖ = 1 by simpa [Metric.mem_sphere] using hz.1.2.2)
      rw [← gap_eq,he] at hh
      exact hh
    obtain ⟨lo,hlo,hl⟩ := (domain_compact b).exists_isMinOn ne gap_cont.continuousOn
    obtain ⟨hi,hhi,hh⟩ := (domain_compact b).exists_isMaxOn ne gap_cont.continuousOn
    exact ⟨_,_,pos lo hlo,pos hi hhi,fun _ hz => ⟨hl hz,hh hz⟩⟩
  · exact ⟨1,1,one_pos,one_pos,fun _ hz => (ne ⟨_,hz⟩).elim⟩

end GapCompact

theorem gap_distance {A : Realization.Gram} (x y : Vec) (ne : x ≠ y) :
    formGap A x y = dist x y ^ 2 * formGap A x (scale (dist x y)⁻¹ (x-y)) := by
  have hp := dist_pos.mpr ne
  unfold formGap
  rw [form_scale,form_symm A x (scale _ _),Hyperbolic.fscale,Hyperbolic.fsub,
    form_symm A y x,form_difference]
  field_simp
  ring

theorem formGap_bound {b : ℝ} (hb : 1 < b) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ A : Realization.Gram, slots A ∈ shapeSet b →
      ∀ x y, Block A x → Block A y →
      r * dist x y^2 ≤ formGap A x y ∧ formGap A x y ≤ R * dist x y^2 := by
  obtain ⟨r,R,pr,pR,h⟩ := GapCompact.gap_uniform hb
  refine ⟨r,R,pr,pR,?_⟩
  intro A hA x y hx hy
  by_cases ne : x = y
  · subst y
    simp [formGap,pow_two]
  have hp := dist_pos.mpr ne
  let u := scale (dist x y)⁻¹ (x-y)
  have hu : mass u = 0 := by
    simp [mass,u,scale,← Finset.mul_sum,Finset.sum_sub_distrib,hx.total,hy.total]
  have hn : ‖u‖ = 1 := by
    change ‖(dist x y)⁻¹ • (x-y)‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← dist_eq_norm,inv_mul_cancel₀ hp.ne']
  have he := h _ (GapCompact.domain_mem hA hx hu hn)
  rw [GapCompact.gap_eq] at he
  rw [gap_distance x y ne,mul_comm (dist x y^2)]
  exact ⟨mul_le_mul_of_nonneg_right he.1 (sq_nonneg _),mul_le_mul_of_nonneg_right he.2 (sq_nonneg _)⟩

end
end CFMP7.Descent.Rigidity
