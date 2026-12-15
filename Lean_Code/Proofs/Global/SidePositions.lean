import Lean_Code.Proofs.Global.NextCorner

/-! R2 Lemma 7.2. Distinct sides cannot have the same endpoints,
irrespective of their parameterizations. -/
noncomputable section
namespace CFMPA.Sharp.OrientedSides
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set Filter Topology
open scoped unitInterval Classical

variable {X F : Type} {t : F → Triangle} {β : F → Plane → X}
    {a : SideAtlas t β} {η : F → ℝ} (o : OrientedSides a η)

private theorem half (f : I → XY) (hc : Continuous f)
    (h : ∀ u, u ≠ 0 → u ≠ 1 → f u ∈ openSegment ℝ (f 0) (f 1))
    (v : XY) (hd : det (f 1-f 0) v ≠ 0) :
    ∃ u, u ≠ 0 ∧ u ≠ 1 ∧ f u = (2:ℝ)⁻¹ • (f 0 + f 1) := by
  let g (u : I) := det (f u-f 0) v / det (f 1-f 0) v
  have hg : Continuous g := by unfold g det; fun_prop
  have h0 : g 0 = 0 := by simp [g,det]
  have h1 : g 1 = 1 := div_self hd
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 1 hg (show (2:ℝ)⁻¹ ∈ Icc (g 0) (g 1) by
    rw [h0,h1];norm_num)
  have he : u ≠ 0 := fun h => by rw [h,h0] at hu;norm_num at hu
  have hf : u ≠ 1 := fun h => by rw [h,h1] at hu;norm_num at hu
  obtain ⟨s,w,hs,hw,hsw,eq⟩ := h u he hf
  have hw' : w = (2:ℝ)⁻¹ := by
    unfold g at hu
    rw [← eq,show s • f 0 + w • f 1 - f 0 = w • (f 1-f 0) by
      rw [show s = 1-w by linarith];module,
      show det (w • (f 1-f 0)) v = w * det (f 1-f 0) v by simp [det]; ring,
      mul_div_cancel_right₀ _ hd] at hu
    exact hu
  exact ⟨u,he,hf,by rw [← eq,show s = (2:ℝ)⁻¹ by linarith,hw',smul_add]⟩

include o in
theorem hit_middle (b : Dart F) : ∃ u, u ≠ 0 ∧ u ≠ 1 ∧
    liftK (a.atH b u) = (2:ℝ)⁻¹ • (liftK (a.atH b 0) + liftK (a.atH b 1)) := by
  obtain ⟨_,_,l,_,_,_,_,_,hd⟩ := o.orientation b
  exact half (K ∘ a.edge b) (K_continuous.comp (a.cont b)) (o.segment b)
    (liftK ((t b.1).vertex l) - liftK (a.atH b 0)) (right_ne_zero_of_mul hd.ne')

include o in
theorem same_edge {b c : Dart F} (h : b.1 = c.1)
    (he : liftK (a.atH b 0) + liftK (a.atH b 1) = liftK (a.atH c 0) + liftK (a.atH c 1)) :
    b = c := by
  obtain ⟨u,h0,h1,hu⟩ := o.hit_middle b
  obtain ⟨w,_,_,hw⟩ := o.hit_middle c
  rw [he,← hw] at hu
  have e : a.edge c w = a.edge b u := congrArg Subtype.val (liftK_inj hu.symm)
  obtain ⟨i,k⟩ := b
  obtain ⟨j,l⟩ := c
  change i = j at h
  subst j
  exact Prod.ext rfl (congrArg Prod.fst (a.unique i k u h0 h1 l w e)).symm

theorem ordered (b : Dart F) :
    ∃ i k l : Fin 3, i ≠ k ∧ k ≠ l ∧ l ≠ i ∧
    0 < η b.1 * orient ((t b.1).vertex i) ((t b.1).vertex k) ((t b.1).vertex l) ∧
    ((0 < o.sign b ∧ (t b.1).vertex i = a.atH b 0 ∧ (t b.1).vertex k = a.atH b 1) ∨
    (o.sign b < 0 ∧ (t b.1).vertex i = a.atH b 1 ∧ (t b.1).vertex k = a.atH b 0)) := by
  obtain ⟨i,k,l,e1,e2,e3,hi,hk,hd⟩ := o.orientation b
  rw [mul_assoc,← hi,← hk] at hd
  rcases mul_pos_iff.mp hd with ⟨hs,hp⟩|⟨hs,hp⟩
  · exact ⟨i,k,l,e1,e2,e3,hp,.inl ⟨hs,hi,hk⟩⟩
  refine ⟨k,i,l,e1.symm,e3.symm,e2.symm,?_,.inr ⟨hs,hk,hi⟩⟩
  unfold orient det at *
  simp only [Prod.fst_sub,Prod.snd_sub] at hp ⊢
  linear_combination hp

end CFMPA.Sharp.OrientedSides
