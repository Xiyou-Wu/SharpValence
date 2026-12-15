import Lean_Code.Foundations.Descent.LogDisk

/-! R2. Exact tangent vector and supporting line inequality for a
logarithmic disk. -/
namespace CFMP7.Descent.LogDisk
open Real Set
noncomputable section

variable {r s : ℝ} (a : ℝ)

theorem Good.dX (h : Good r) : HasDerivAt (X r) (-R r a * sin a) a := by
  have hd := ((((hasDerivAt_sin a).const_mul r).pow 2).const_sub 1).sqrt (h.rad a).ne'
  have hx := ((hd.add ((hasDerivAt_cos a).const_mul r)).log (h.offset a).ne').add_const (area r)
  convert hx using 1
  change _ = ((_ / (2 * D r a) + r * -sin a) / (D r a + r * cos a))
  rw [eq_div_iff (h.offset a).ne']
  unfold R
  norm_num
  field_simp [(h.positive a).ne']
  ring

theorem Good.dY (h : Good r) : HasDerivAt (Y r) (R r a * cos a) a := by
  obtain ⟨hl,hu⟩ := h.bound a
  convert (hasDerivAt_arcsin hl.ne' hu.ne).comp a ((hasDerivAt_sin a).const_mul r) using 1
  unfold R D
  ring

def proj (r a b : ℝ) := cos a * X r b + sin a * Y r b

theorem Good.proj (h : Good r) (b : ℝ) :
    HasDerivAt (LogDisk.proj r a) (R r b * sin (a-b)) b := by
  convert ((h.dX b).const_mul (cos a)).add ((h.dY b).const_mul (sin a)) using 1
  rw [sin_sub]
  ring

private theorem proj_mvt (h : Good r) {x y : ℝ} (hxy : x < y) :
    ∃ c ∈ Ioo x y, proj r a y - proj r a x = R r c * sin (a-c) * (y-x) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (proj r a) (fun b => R r b * sin (a-b))
    hxy (fun b _ => (h.proj a b).continuousAt.continuousWithinAt) (fun b _ => h.proj a b)
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩


theorem projection (h : Good r) (b : ℝ) : proj r a b ≤ support r a := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) b (a-π)
  let c := b - k • (2*π)
  have hc : c ∈ Ico (a-π) (a-π+2*π) := hk
  have he : proj r a b = proj r a c := by
    simp [c,proj,X,Y,D,zsmul_eq_mul,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]
  rw [he]
  change proj r a c ≤ proj r a a
  rcases lt_trichotomy c a with hca|hca|hca
  · obtain ⟨x,hx,hx'⟩ := proj_mvt a h hca
    rw [← sub_nonneg,hx']
    exact mul_nonneg (mul_nonneg (h.curvature x).le
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1,hc.1])))
      (sub_nonneg.mpr hca.le)
  · exact hca ▸ le_rfl
  obtain ⟨x,hx,hx'⟩ := proj_mvt a h hca
  rw [← sub_nonpos,hx',← neg_sub x a,sin_neg]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (h.curvature x).le (neg_nonpos.mpr
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2,hc.2]))))
    (sub_nonneg.mpr hca.le)

end
end CFMP7.Descent.LogDisk
