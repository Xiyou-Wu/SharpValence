import Lean_Code.Proofs.Family.Orientation

/-! R2 §12. Orientation on the regular part of the actual word space.
The oriented atlas consists of the interiors and the unfolded double collars.
A self-isometry acts by the identity on the coordinates in both kinds of charts. -/
noncomputable section
namespace CFMPA.Family.Oriented
open CFMP7 CFMP7.Realization CFMP7.Kernel Equiv CFMPA.Kojima
variable {n : ℕ} [NeZero n] {w : Word n} (M : WordSpace w)

omit [NeZero n] in
theorem regular_orientation (w : Word n) : Spec.Orientation.RegularOrientation (pairing w) := by
  refine ⟨fun _ _ => 1, fun _ => continuousOn_const, fun _ _ _ => one_ne_zero,
    fun t i _ _ _ => ?_⟩
  rw [det, one_mul, one_mul]
  exact one_pos

def atlas (t : Tet n) : Option Idx → TopOrient.Model → M.Space
  | none => chart M t
  | some i => base M ∘ TopOrient.unfoldFace (pairing w) t i

def window (w : Word n) (t : Tet n) : Option Idx → Set TopOrient.Model
  | none => TopOrient.inside
  | some i => TopOrient.zone i ((pairing w).label t i)

theorem atlas_chart (t : Tet n) (k : Option Idx) :
    TopOrient.Chart (atlas M t k) (window w t k) := by
  cases k with
  | none => exact chart_valid M t
  | some i => exact (TopOrient.seam_chart _ _ i).post (base M).isOpenEmbedding

theorem atlas_covers (t : Tet n) (x : TopOrient.Model) (hx : x.val ∈ Spec.Orientation.regular) :
    ∃ k, x ∈ window w t k ∧ chart M t x = atlas M t k x := by
  by_cases h : ∃ i, x.val i = 0
  · obtain ⟨i,hi⟩ := h
    exact ⟨some i, TopOrient.zone_face _ hx hi,
      congrArg (base M) (TopOrient.unfoldFace_left _ _ _ hi.ge).symm⟩
  · refine ⟨none, fun i => ⟨?_,(hx.2.1 i).2⟩, rfl⟩
    exact lt_of_le_of_ne (hx.2.1 i).1 (fun e => h ⟨i,e.symm⟩)

theorem atlas_sign (o : TopOrient.Orientation M.Space) (t : Tet n) (k : Option Idx)
    (x : TopOrient.Model) (hx : x ∈ window w t k) :
    o.sign (atlas M t k) x = o.sign (chart M t) TopOrient.center := by
  let s := o.pull (base M).isOpenEmbedding
  cases k with
  | none => exact TopOrient.interior_sign s t hx
  | some i =>
    have H := TopOrient.color_law s t i
    change x ∈ TopOrient.zone i ((pairing w).label t i) at hx
    rcases lt_trichotomy (x.val i) 0 with h|h|h
    · exact (TopOrient.negative_sign s t i hx h).trans ((congrArg Neg.neg H).trans (neg_neg _))
    · have valid := TopOrient.seam_chart (pairing w) t i
      obtain ⟨part,sub,conn,hx',⟨y,hy,hpos⟩,_⟩ := TopOrient.crosses h valid.opened hx
      exact (s.component valid sub conn hx' hy).trans (TopOrient.positive_sign s t i (sub hy) hpos)
    · exact TopOrient.positive_sign s t i hx h

set_option maxHeartbeats 1500000 in
theorem regular_action (hn : 2 ≤ n) (g : M.Space ≃ᵢ M.Space) :
    Spec.Orientation.RegularOrientation (pairing w) ∧
    ∃ σ : Equiv.Perm (Tet n), ∀ (t : Tet n) (k : Option Idx),
      TopOrient.Chart (atlas M t k) (window w t k) ∧
      window w t k = window w (σ t) k ∧
      g ∘ atlas M t k = atlas M (σ t) k ∧
      ∀ (o : TopOrient.Orientation M.Space) (x : TopOrient.Model), x ∈ window w t k →
        o.sign (g ∘ atlas M t k) x = o.sign (atlas M t k) x := by
  obtain ⟨F,hF⟩ := M.extract M hn g
  have act (t : Tet n) (x : TopOrient.Model) : g (chart M t x) = chart M (F.f t) x := by
    let a := TopOrient.asPiece x
    let u := blockHomeomorph standard (M.A t) a
    obtain ⟨v,hv,he⟩ := hF t u
    change g (M.includePiece t u) = M.includePiece (F.f t)
      (blockHomeomorph standard (M.A (F.f t)) a)
    rw [he]
    apply congrArg
    apply Subtype.ext
    exact hv.trans (congrArg (fun A => changeBlock standard A a.val) (M.gram M hn F t))
  have σ (t : Tet n) : F.σ t = Equiv.refl _ := (F.image hn t.1 t.2).2
  have lab (t : Tet n) (i : Idx) : (pairing w).label t i = (pairing w).label (F.f t) i := by
    apply Equiv.ext
    intro j
    simpa only [σ,Equiv.refl_apply] using F.label t i j
  have mate (t : Tet n) (i : Idx) : F.f ((pairing w).mate t i) = (pairing w).mate (F.f t) i := by
    simpa only [σ,Equiv.refl_apply] using F.mate t i
  refine ⟨regular_orientation w, F.f, fun t k => ⟨atlas_chart M t k, ?_⟩⟩
  have hw : window w t k = window w (F.f t) k := by
    cases k with
    | none => rfl
    | some i => simp only [window,lab t]
  have hg : g ∘ atlas M t k = atlas M (F.f t) k := by
    cases k with
    | none => exact funext (act t)
    | some i =>
      funext x
      simp only [atlas,Function.comp_apply,TopOrient.unfoldFace]
      split
      · exact act t x
      · rw [← mate, ← lab t]
        exact act _ _
  refine ⟨hw,hg,fun o x hx => ?_⟩
  rw [hg, atlas_sign M o _ _ x (hw ▸ hx), atlas_sign M o _ _ x hx]
  exact preserved_sign M o _ _ _ TopOrient.center_inside

open Spec.Orientation Matrix

/-- The nonzero densities defining the regular orientation have one common
sign. The proof uses the actual face transitions including loop gluings. -/
theorem density_sign (f : Tet n → Vec → ℝ)
    (hc : ∀ t, ContinuousOn (f t) Spec.Orientation.regular)
    (hne : ∀ t x, x ∈ Spec.Orientation.regular → f t x ≠ 0)
    (htr : ∀ t i x, x ∈ Spec.Orientation.regular → x i = 0 →
      0 < f t x * (transition i ((pairing w).label t i)).det *
        f ((pairing w).mate t i) (x ᵥ* transition i ((pairing w).label t i)))
    (s t : Tet n) {x y : Vec} (hx : x ∈ Spec.Orientation.regular) (hy : y ∈ Spec.Orientation.regular) :
    0 < f s x ↔ 0 < f t y := by
  have pos (u : Tet n) {a b : Vec} (ha : a ∈ Spec.Orientation.regular) (hb : b ∈ Spec.Orientation.regular)
      (hp : 0 < f u a) : 0 < f u b := by
    by_contra! h
    obtain ⟨z,hz,e⟩ := convex_regular.isPreconnected.intermediate_value hb ha (hc u)
      (show (0:ℝ) ∈ Set.Icc (f u b) (f u a) from ⟨h,hp.le⟩)
    exact hne _ _ hz e
  let c (u : Tet n) : Set Unit := fun _ => 0 < f u x
  have step (u : Tet n) (i : Idx) : c u = c ((pairing w).mate u i) := by
    have hz : Spec.Orientation.midpoint i i = 0 := by simp [Spec.Orientation.midpoint]
    have h := htr u i _ (midpoint_regular i) hz
    rw [det, mul_one, transition_face _ _ hz, move_midpoint] at h
    ext _
    change 0 < f u x ↔ 0 < f ((pairing w).mate u i) x
    constructor
    · intro hux
      exact pos _ (midpoint_regular _) hx
        (pos_of_mul_pos_right h (pos _ hx (midpoint_regular _) hux).le)
    · intro hux
      exact pos _ (midpoint_regular _) hx
        (pos_of_mul_pos_left h (pos _ hx (midpoint_regular _) hux).le)
  have he : () ∈ c s ↔ () ∈ c t := by rw [dual_connected w c step s t]
  exact he.trans ⟨pos _ hx hy,pos _ hy hx⟩

/-- Every self-isometry preserves the sign in every regular orientation
on the actual regular block charts, including the open paired faces. -/
theorem density_action (hn : 2 ≤ n) (g : M.Space ≃ᵢ M.Space) :
    ∃ σ : Equiv.Perm (Tet n), (∀ t, g ∘ chart M t = chart M (σ t)) ∧
      ∀ f : Tet n → Vec → ℝ, (∀ t, ContinuousOn (f t) Spec.Orientation.regular) →
        (∀ t x, x ∈ Spec.Orientation.regular → f t x ≠ 0) →
        (∀ t i x, x ∈ Spec.Orientation.regular → x i = 0 →
          0 < f t x * (transition i ((pairing w).label t i)).det *
            f ((pairing w).mate t i) (x ᵥ* transition i ((pairing w).label t i))) →
        ∀ (t : Tet n) (x : TopOrient.Model), x.val ∈ Spec.Orientation.regular →
          0 < f t x.val * f (σ t) x.val := by
  obtain ⟨σ,hσ⟩ := action M hn g
  refine ⟨σ,hσ,fun f hc hne htr t x hx => ?_⟩
  have h := density_sign f hc hne htr t (σ t) hx hx
  rcases (hne t _ hx).lt_or_gt with a|a
  · exact mul_pos_of_neg_of_neg a (lt_of_le_of_ne (le_of_not_gt (mt h.mpr a.not_gt)) (hne _ _ hx))
  · exact mul_pos a (h.mp a)

end CFMPA.Family.Oriented
