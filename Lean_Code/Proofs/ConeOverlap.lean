import Lean_Code.Proofs.Local.WallIso

/-! A common ray in two open polar cones gives common points of their
truncated blocks, with positive coefficients even on a truncation wall. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Kernel
variable {I : Type} {n : I → V4}

private theorem correct (hn : WallNormals n) (a : Tile n) (v : Vec)
    (hv : ∀ i, 0 < v i) (k : I) (h : 0 < lorentz (n k) (a.F v)) :
    ∃ w : Vec, (∀ i, 0 < w i) ∧ (∀ i, row a.A w i ≤ 0) ∧
      a.F w = a.F v - lorentz (n k) (a.F v) • n k := by
  have ex : ∃ i, a.label i = k := by
    by_contra! hh
    let f : V4 →ₗ[ℝ] ℝ := {
      toFun := fun u => lorentz u (n k)
      map_add' := fun _ _ => lorentz_add _ _ _
      map_smul' := fun _ _ => lorentz_scale _ _ _ }
    rw [lorentz_swap] at h
    change 0 < f (a.F v) at h
    rw [a.expansion,map_sum] at h
    apply h.not_ge
    apply Finset.sum_nonpos
    intro i _
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hv i).le
      ((hn.2 _ _ (hh i)).1.trans (by norm_num))
  obtain ⟨i,rfl⟩ := ex
  rw [a.cut]
  let w := v - row a.A v i • (Pi.single i (1:ℝ) : Vec)
  have he : a.F w = a.F v - row a.A v i • n (a.label i) := by
    rw [a.col]; simp [w]
  have hi : row a.A w i = 0 := by
    rw [← a.cut,he,lorentz_swap]
    have se : ∀ u v : V4, lorentz (u-v) (n (a.label i)) =
        lorentz u (n (a.label i)) - lorentz v (n (a.label i)) := by
      intro u v; rw [sub_eq_add_neg,lorentz_add,← neg_one_smul ℝ v,lorentz_scale]; ring
    rw [se,lorentz_scale,a.product,a.A.diag,lorentz_swap,a.cut]; ring
  have hp (j) : 0 < w j := by
    by_cases ne : j = i
    · subst j
      obtain ⟨l,hl⟩ := exists_ne i
      have hh := pair_le (x := v) (fun u => (hv u).le) hl
      have hu := row_upper a.A (x := v) (fun u => (hv u).le) i
      unfold excess at hu
      simp only [w,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      linarith [hv l]
    simpa [w,Pi.single_apply,ne] using hv j
  refine ⟨w,hp,fun j => ?_,he⟩
  by_cases ne : j = i
  · exact ne.symm ▸ hi.le
  have nn := fun u => (hp u).le
  have hu := row_upper a.A nn i
  have hv' := row_upper a.A nn j
  unfold excess at *
  linarith only [hi,hu,hv',pair_le nn ne]

private theorem ray_piece (a : Tile n) (v : Vec) (hv : ∀ i, 0 < v i)
    (hc : ∀ i, row a.A v i ≤ 0) :
    ∃ x : Piece a.A, (∀ i, 0 < x.val i) ∧
      a.F (Realization.normalize a.A x.val) =
        (Real.sqrt (-lorentz (a.F v) (a.F v)))⁻¹ • a.F v := by
  let r := (∑ i, v i)⁻¹
  have hr : 0 < r := inv_pos.mpr (Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty)
  have hp (i) : 0 < Realization.scale r v i := mul_pos hr (hv i)
  have hb : Block a.A (Realization.scale r v) := by
    refine ⟨fun i => (hp i).le,?_,fun i => ?_⟩
    · simp only [Realization.scale,← Finset.mul_sum]
      exact inv_mul_cancel₀ (Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty).ne'
    rw [row_scale]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hc i)
  refine ⟨⟨_,hb⟩,hp,?_⟩
  rw [normalize_scale _ hr,a.gram,← map_smul]
  rfl

theorem cone_overlap (hn : WallNormals n) (a b : Tile n) (_ha : Ordinary a.A)
    (_hb : Ordinary b.A) (v w : Vec) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (eq : a.F v = b.F w) :
    ∃ (x : Piece a.A) (y : Piece b.A), (∀ i, 0 < x.val i) ∧ (∀ i, 0 < y.val i) ∧
      a.point hn x = b.point hn y := by
  have ex : ∃ s t : Vec, (∀ i, 0 < s i) ∧ (∀ i, 0 < t i) ∧
      (∀ i, row a.A s i ≤ 0) ∧ (∀ i, row b.A t i ≤ 0) ∧ a.F s = b.F t := by
    by_cases H : ∃ k, 0 < lorentz (n k) (a.F v)
    · obtain ⟨k,h⟩ := H
      obtain ⟨s,hs,cs,es⟩ := correct hn a v hv k h
      rw [eq] at h es
      obtain ⟨t,ht,ct,et⟩ := correct hn b w hw k h
      exact ⟨s,t,hs,ht,cs,ct,es.trans et.symm⟩
    push Not at H
    exact ⟨v,w,hv,hw,fun i => (a.cut _ _).symm.trans_le (H _),
      fun i => by rw [← b.cut,← eq]; exact H _,eq⟩
  obtain ⟨s,t,hs,ht,cs,ct,e⟩ := ex
  obtain ⟨x,hx,ex⟩ := ray_piece a s hs cs
  obtain ⟨y,hy,ey⟩ := ray_piece b t ht ct
  refine ⟨x,y,hx,hy,Subtype.ext ?_⟩
  rw [e] at ex
  exact ex.trans ey.symm
end CFMPA.Kojima
