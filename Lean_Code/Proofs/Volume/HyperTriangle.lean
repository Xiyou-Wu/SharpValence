import Lean_Code.Proofs.Volume.ArcOrder

/-! R2 Lemma 7.2. All nondegenerate geodesic triangles, using the
left-to-right order of the abscissae in the conformal upper half-plane.
A vertical side can be on either side. At a proper middle abscissa
the two incident rays point in opposite horizontal directions. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory Arc

variable {a b c : ℝ} {g h k : Arc}

theorem vertical_left (hab : a < b) (hg : 0 < g.height a) (hh : 0 < g.height b)
    (he : g.height b = h.height b) (hlt : g.height a < h.height a) :
    area (band a b g h) = π -
      ((π/2 - g.incl a) + (π/2 + h.incl a) + |g.incl b - h.incl b|) := by
  have hc := center_left hab hh he hg hlt
  have h1 := covers_of_endpoints hg hh
  have h2 := covers_of_endpoints (hg.trans hlt) (show 0 < h.height b from he ▸ hh)
  rw [band_area hab.le h1 h2 (below_left hh he h1 h2 hc),
    abs_of_pos (sub_pos.mpr (incl_lt (he ▸ hh) he.symm hc))]
  ring

theorem vertical_right (hab : a < b) (hg : 0 < g.height a) (hh : 0 < g.height b)
    (he : g.height a = h.height a) (hlt : g.height b < h.height b) :
    area (band a b g h) = π -
      (|h.incl a - g.incl a| + (π/2 + g.incl b) + (π/2 - h.incl b)) := by
  have hc := center_right hab hg he hh hlt
  have h1 := covers_of_endpoints hg hh
  have h2 := covers_of_endpoints (show 0 < h.height a from he ▸ hg) (hh.trans hlt)
  rw [band_area hab.le h1 h2 (below_right hg he h1 h2 hc),
    abs_of_pos (sub_pos.mpr (incl_lt hg he hc))]
  ring

def region (a b c : ℝ) (g h k : Arc) :=
  if g.height b < k.height b then band a b g k ∪ band b c h k
  else band a b k g ∪ band b c k h

def angles (a b c : ℝ) (g h k : Arc) : Fin 3 → ℝ :=
  ![|k.incl a - g.incl a|, π - |h.incl b - g.incl b|, |h.incl c - k.incl c|]

theorem triangle_area (hab : a < b) (hbc : b < c)
    (ha : 0 < g.height a) (hb : 0 < g.height b) (hc : 0 < h.height c)
    (ea : g.height a = k.height a) (eb : g.height b = h.height b)
    (ec : h.height c = k.height c) (hne : g.height b ≠ k.height b) :
    area (region a b c g h k) = π - ∑ i, angles a b c g h k i := by
  have hkA : 0 < k.height a := ea ▸ ha
  have hkC : 0 < k.height c := ec ▸ hc
  have hkB := covers_of_endpoints hkA hkC b ⟨hab.le,hbc.le⟩
  have hhB : 0 < h.height b := eb ▸ hb
  have hg := covers_of_endpoints ha hb
  have hh := covers_of_endpoints hhB hc
  have hkl := covers_of_endpoints hkA hkB
  have hkr := covers_of_endpoints hkB hkC
  simp [angles,Fin.sum_univ_succ]
  rcases hne.lt_or_gt with hu|hu
  · have hl := center_right hab ha ea hb hu
    have hr := center_left hbc hc ec hhB (eb ▸ hu)
    rw [region,if_pos hu,band_union hg hh,
      band_area hab.le hg hkl (below_right ha ea hg hkl hl),
      band_area hbc.le hh hkr (below_left hc ec hh hkr hr),
      abs_of_pos (sub_pos.mpr (incl_lt ha ea hl)),
      abs_of_pos (sub_pos.mpr (incl_lt hb eb (hl.trans hr))),
      abs_of_pos (sub_pos.mpr (incl_lt hkC ec.symm hr))]
    ring
  · have hl := center_right hab hkA ea.symm hkB hu
    have hr := center_left hbc hkC ec.symm hkB (eb ▸ hu)
    rw [region,if_neg hu.not_gt,band_union hkl hkr,
      band_area hab.le hkl hg (below_right hkA ea.symm hkl hg hl),
      band_area hbc.le hkr hh (below_left hkC ec.symm hkr hh hr),
      abs_of_neg (sub_neg.mpr (incl_lt hkA ea.symm hl)),
      abs_of_neg (sub_neg.mpr (incl_lt hhB eb.symm (hr.trans hl))),
      abs_of_neg (sub_neg.mpr (incl_lt hc ec hr))]
    ring

end CFMPA.HalfPlane
