import Lean_Code.Proofs.Global.Normalization

/-! R2 Proposition 2.1. The directional Schläfli identity suffices because
its right side is already the differential of an explicit primitive.
Compare the two functions on each straight segment in a small ball. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization CFMPA.Hessian Set Filter Topology Real

theorem directional_deriv (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ domain, ∀ w : Six, HasDerivAt (fun t : ℝ => V (x+t•w)) (schlafli x w) 0)
    (x : Six) (hx : x ∈ domain) : HasFDerivAt V (schlafli x) x := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp open_domain x hx
  apply ((dual_deriv v x hx).add_const (V x - dualValue v x)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  let w := y - x
  let g := fun t : ℝ => x + t • w
  have hg (t : ℝ) : HasDerivAt g w t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const w).const_add x)
  let F := fun t => V (g t) - dualValue v (g t)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F 0 t := by
    have hm : g t ∈ domain := hb ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy
      (by rw [segment_eq_image'];exact ⟨t,ht,rfl⟩))
    have ht' : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id' _).sub_const t
    have hV : HasDerivAt (V ∘ g) (schlafli (g t) w) t := by
      have hh := hd (g t) hm w
      have hh' : HasDerivAt (fun s : ℝ => V (g t + s • w)) (schlafli (g t) w) (t-t) :=
        by rw [sub_self]; exact hh
      have hc := hh'.comp (h := fun u : ℝ => u - t) t ht'
      rw [mul_one] at hc
      apply hc.congr_of_eventuallyEq
      refine Eventually.of_forall fun s => ?_
      simp only [Function.comp_apply,g,sub_smul]
      congr 1
      abel
    have hu := hV.sub ((dual_deriv v _ hm).comp_hasDerivAt t (hg t))
    rw [sub_self] at hu
    exact hu
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f:=F) (C:=0) (fun t ht => (he t ht).differentiableAt)
    (fun t ht => by rw [(he t ht).deriv,norm_zero]) (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1)
    (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)
  have eq : F 1 = F 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
  have g1 : g 1 = y := by simp [g,w]
  have g0 : g 0 = x := by simp [g]
  simp only [F,g1,g0] at eq
  linarith

theorem normalized_directional (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ domain, ∀ w : Six, HasDerivAt (fun t : ℝ => V (x+t•w)) (schlafli x w) 0)
    (hl : Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v)) :
    EqOn V (dualValue v) domain :=
  normalized_unique v V (directional_deriv v V hd) hl

theorem directional_to_fderiv (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ domain, ∀ w : Six, HasDerivAt (fun t : ℝ => V (x+t•w)) (schlafli x w) 0)
    (hl : Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v)) :
    ∀ x ∈ domain, HasFDerivAt V (schlafli x) x := by
  intro x hx
  apply (dual_deriv v x hx).congr_of_eventuallyEq
  filter_upwards [open_domain.mem_nhds hx] with y hy
  exact normalized_directional v V hd hl hy

end CFMPA.Global
