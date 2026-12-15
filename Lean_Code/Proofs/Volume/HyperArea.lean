import Lean_Code.Proofs.Volume.Semicircle

/-! R2 Lemma 7.2. Hyperbolic area on a band between two semicircles
is the difference of the endpoint rotations of their tangent lines. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory

def density (p : ℝ × ℝ) := 1/p.2^2
def area (S : Set (ℝ × ℝ)) := ∫ p in S, density p
def band (a b : ℝ) (g h : Arc) :=
  {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g.height p.1) (h.height p.1)}

theorem band_compact (a b : ℝ) (g h : Arc) : IsCompact (band a b g h) := by
  refine (isCompact_Icc.prod (isCompact_Icc (a:=0) (b:=h.radius))).of_isClosed_subset
    (s:=Icc a b ×ˢ Icc 0 h.radius) ?_ ?_
  · exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (g.height_cont.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (h.height_cont.comp continuous_fst)))
  · intro p hp
    have hu : h.height p.1 ≤ h.radius :=
      (Real.sqrt_le_iff.mpr ⟨h.pos.le,sub_le_self _ (sq_nonneg _)⟩)
    exact ⟨hp.1,(sqrt_nonneg _).trans hp.2.1,hp.2.2.trans hu⟩

variable {a b c : ℝ} {g h k l : Arc}

theorem band_integrable (hg : g.Covers a b) (h : Arc) :
    IntegrableOn density (band a b g h) := by
  refine ContinuousOn.integrableOn_compact (band_compact _ _ _ _)
    (continuousOn_const.div (continuous_snd.pow 2).continuousOn ?_)
  intro p hp
  exact pow_ne_zero _ ((hg _ hp.1).trans_le hp.2.1).ne'

theorem vertical_integral (hp : 0 < a) (hab : a ≤ b) :
    (∫ y in Icc a b, 1/y^2) = 1/a - 1/b := by
  have hd (x) (hx : x ∈ uIcc a b) : HasDerivAt (fun x : ℝ => -x⁻¹) (1/x^2) x := by
    rw [uIcc_of_le hab] at hx
    simpa only [neg_div,neg_neg] using ((hasDerivAt_id' x).inv (hp.trans_le hx.1).ne').neg
  have hc : ContinuousOn (fun x : ℝ => 1/x^2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuous_id.pow 2).continuousOn
      fun x hx => pow_ne_zero _ (hp.trans_le hx.1).ne'
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [one_div]
  ring

theorem band_area (hab : a ≤ b) (hg : g.Covers a b) (hh : h.Covers a b)
    (ho : ∀ x ∈ Icc a b, g.height x ≤ h.height x) :
    area (band a b g h) = g.incl a - g.incl b - (h.incl a - h.incl b) := by
  have hm := (band_compact a b g h).measurableSet
  have hi : Integrable ((band a b g h).indicator density) :=
    (integrable_indicator_iff hm).mpr (band_integrable hg h)
  have he (x : ℝ) : (∫ y, (band a b g h).indicator density (x,y)) =
      (Icc a b).indicator (fun z => 1/g.height z - 1/h.height z) x := by
    by_cases hx : x ∈ Icc a b
    · have h1 (y : ℝ) : (band a b g h).indicator density (x,y) =
          (Icc (g.height x) (h.height x)).indicator (fun y => 1/y^2) y := by
        simp only [indicator,band,mem_setOf_eq,hx,true_and,density]
      simp_rw [h1]
      rw [indicator_of_mem hx,integral_indicator measurableSet_Icc,
        vertical_integral (hg x hx) (ho x hx)]
    simp only [indicator,band,mem_setOf_eq,hx,false_and,↓reduceIte,integral_zero]
  have hc (u : Arc) (hu : u.Covers a b) :
      IntervalIntegrable (fun x => 1/u.height x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div u.height_cont.continuousOn (fun x hx => (hu x hx).ne')
  rw [area,← integral_indicator hm,show (volume : Measure (ℝ × ℝ)) =
    volume.prod volume by rfl,integral_prod _ hi]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_sub (hc _ hg) (hc _ hh),
    g.integral_reciprocal hab hg,h.integral_reciprocal hab hh]

theorem band_union (hg : g.Covers a b) (hk : k.Covers b c) (h l : Arc) :
    area (band a b g h ∪ band b c k l) = area (band a b g h) + area (band b c k l) := by
  have hd : AEDisjoint volume (band a b g h) (band b c k l) := by
    apply measure_mono_null (t:=({b} : Set ℝ) ×ˢ (univ : Set ℝ))
    · intro p hp
      exact ⟨le_antisymm hp.1.1.2 hp.2.1.1,mem_univ _⟩
    change (volume.prod volume) _ = 0
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  exact integral_union_ae hd (band_compact _ _ _ _).measurableSet.nullMeasurableSet
    (band_integrable hg h) (band_integrable hk l)

end CFMPA.HalfPlane
