import Lean_Code.Proofs.Volume.HyperArea

/-! Order of intersecting geodesic arcs and their tangent angles. -/
noncomputable section
namespace CFMPA.HalfPlane.Arc
open Real Set

variable {a b x y : ℝ} {g h : Arc}

theorem covers_of_endpoints (ha : 0 < g.height a) (hb : 0 < g.height b) :
    g.Covers a b := by
  intro t ht
  apply Real.sqrt_pos.mpr
  have h1 := (g.ratio ha).2
  have h2 := (g.ratio hb).1
  rw [div_lt_iff₀ g.pos] at h1
  rw [lt_div_iff₀ g.pos] at h2
  nlinarith only [mul_pos (show 0 < g.radius-(g.center-t) by linarith [ht.1])
    (show 0 < g.radius+(g.center-t) by linarith [ht.2])]

theorem incl_tan (hg : 0 < g.height x) :
    tan (g.incl x) = (g.center - x)/g.height x := by
  have hp := g.pos
  rw [tan_eq_sin_div_cos,g.incl_sin hg,g.incl_cos hg]
  field_simp

theorem incl_lt (hg : 0 < g.height x) (he : g.height x = h.height x)
    (hc : g.center < h.center) : g.incl x < h.incl x := by
  have hh : 0 < h.height x := he ▸ hg
  rw [← strictMonoOn_tan.lt_iff_lt (g.incl_range hg) (h.incl_range hh),
    incl_tan hg,incl_tan hh,he]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hc _) hh

theorem crossed (hg : 0 < g.height x) (he : g.height x = h.height x)
    (hg' : 0 < g.height y) (hh' : 0 < h.height y) :
    h.height y ^ 2 - g.height y ^ 2 = 2 * (h.center - g.center) * (y - x) := by
  have hh : 0 < h.height x := he ▸ hg
  have h1 := g.hsq hg
  rw [he,h.hsq hh] at h1
  rw [h.hsq hh',g.hsq hg']
  linarith only [h1]

theorem center_right (hab : a < b) (hg : 0 < g.height a)
    (he : g.height a = h.height a) (hg' : 0 < g.height b)
    (hlt : g.height b < h.height b) : g.center < h.center := by
  have H := crossed hg he hg' (hg'.trans hlt)
  by_contra! h
  nlinarith only [H,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hab.le),
    mul_pos (sub_pos.mpr hlt) (add_pos hg' (hg'.trans hlt))]

theorem center_left (hab : a < b) (hg : 0 < g.height b)
    (he : g.height b = h.height b) (hg' : 0 < g.height a)
    (hlt : g.height a < h.height a) : h.center < g.center := by
  have H := crossed hg he hg' (hg'.trans hlt)
  by_contra! h
  nlinarith only [H,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hab.le),
    mul_pos (sub_pos.mpr hlt) (add_pos hg' (hg'.trans hlt))]

theorem below_right (hg : 0 < g.height a) (he : g.height a = h.height a)
    (hg' : g.Covers a b) (hh' : h.Covers a b) (hc : g.center < h.center) :
    ∀ x ∈ Icc a b, g.height x ≤ h.height x := by
  intro x hx
  have H := crossed hg he (hg' x hx) (hh' x hx)
  exact (sq_le_sq₀ (hg' x hx).le (hh' x hx).le).mp (by
    linarith only [H,mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hx.1)])

theorem below_left (hg : 0 < g.height b) (he : g.height b = h.height b)
    (hg' : g.Covers a b) (hh' : h.Covers a b) (hc : h.center < g.center) :
    ∀ x ∈ Icc a b, g.height x ≤ h.height x := by
  intro x hx
  have H := crossed hg he (hg' x hx) (hh' x hx)
  exact (sq_le_sq₀ (hg' x hx).le (hh' x hx).le).mp (by
    linarith only [H,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc.le) (sub_nonpos.mpr hx.2)])

end CFMPA.HalfPlane.Arc
