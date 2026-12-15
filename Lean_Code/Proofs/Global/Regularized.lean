import Lean_Code.Proofs.Global.Shell

/-! A continuous cutoff of the volume density, agreeing with the true
density on both the original and the moving block for small variations.
The cutoff is never used inside the block itself. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian Set Filter Topology MeasureTheory Real
open scoped Classical

def normSq (x : Six) (p : Param) := -quad (lengthGram x) (point p)

theorem normSq_cont : Continuous (Function.uncurry normSq) := by
  have hc (i j) : Continuous (fun x : Six => lengthGram x i j) := by
    by_cases h : i = j
    · simp [h,gram_diag]; exact continuous_const
    simp only [gram_entry _ i j h]; fun_prop
  have hx (i) : Continuous (fun a : Six × Param => point a.2 i) :=
    ((continuous_apply i).comp point_cont).comp continuous_snd
  unfold Function.uncurry normSq quad Matrix.mulVec dotProduct
  exact (continuous_finset_sum _ (fun i _ => (hx i).mul
    (continuous_finset_sum _ (fun j _ => ((hc i j).comp continuous_fst).mul (hx j))))).neg

theorem normSq_shape (x : Six) (hx : ∀ i, 0 < x i) (p : Param) :
    normSq x p = q (shape x hx) p := by
  rw [normSq,lengthGram_shape x hx,quad,← form_matrix]; rfl

theorem gram_cont (i j) : Continuous (fun x : Six => lengthGram x i j) := by
  by_cases h : i = j
  · simp [h,gram_diag]; exact continuous_const
  simp only [gram_entry _ i j h]; fun_prop

theorem normSq_open (c : ℝ) : IsOpen {a : Six × Param | c < normSq a.1 a.2} := by
  have ht := isOpen_lt (continuous_const (X := Six × Param) (y := c)) normSq_cont
  exact ht

theorem bad_open : IsOpen {a : Six × Param | ∃ k, 0 < level (lengthGram a.1 k) a.2} := by
  simp only [setOf_exists]
  refine isOpen_iUnion fun k => isOpen_lt continuous_const ?_
  exact continuous_finset_sum _ fun j _ =>
    (((continuous_apply j).comp point_cont).comp continuous_snd).mul
      ((gram_cont k j).comp continuous_fst)

theorem bound0 (x : Six) (hx : ∀ i, 0 < x i) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ region (shape x hx), c < normSq x z := by
  let A := shape x hx
  have hcx := normSq_cont.comp (show Continuous (fun z : Param => (x,z)) from continuous_const.prodMk continuous_id)
  change Continuous (fun z : Param => normSq x z) at hcx
  obtain ⟨p,hp,hmin⟩ := (region_compact A).exists_isMinOn
    ⟨_,mem_of_mem_nhds (region_nhds A)⟩ (f := normSq x)
    hcx.continuousOn
  let c := normSq x p / 2
  have hpos : 0 < normSq x p := by rw [normSq_shape x hx]; exact q_pos A hp
  have hl (z) (hz : z ∈ region A) : c < normSq x z := (half_lt_self hpos).trans_le (hmin hz)
  exact ⟨c,half_pos hpos,hl⟩

private theorem tube {x : Six} {S : Set Param} {U : Set (Six × Param)}
    (hs : IsCompact S) (hu : IsOpen U) (h : ∀ z ∈ S, (x,z) ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ S, (y,z) ∈ U := by
  obtain ⟨s,t,ho,_,hxs,ht,hst⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) hs hu
      (by rintro ⟨u,z⟩ ⟨he,hz⟩; change u = x at he; subst u; exact h z hz)
  filter_upwards [ho.mem_nhds (hxs (mem_singleton x))] with y hy
  exact fun z hz => hst (show (y,z) ∈ s ×ˢ t from ⟨hy,ht hz⟩)

theorem tube_bound (x : Six) (hx : ∀ i, 0 < x i) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x,
      (∀ p ∈ region (shape x hx), c < normSq y p) ∧
      (∀ hy : ∀ i, 0 < y i, ∀ p ∈ region (shape y hy), c < normSq y p) := by
  obtain ⟨c,hc,hl⟩ := bound0 x hx
  let A := shape x hx
  have h1 := tube (x := x) (region_compact A) (normSq_open c) hl
  have h2 := tube (x := x) simplex_compact ((normSq_open c).union bad_open)
    (by
      intro z hz
      by_cases he : z ∈ region A
      · exact Or.inl (hl z he)
      right
      change ∃ k, 0 < level (lengthGram x k) z
      rw [lengthGram_shape x hx]
      by_contra! hbad
      exact he ⟨hz,point_total z,hbad⟩)
  refine ⟨c,hc,?_⟩
  filter_upwards [h1,h2] with y hy hy'
  refine ⟨hy,?_⟩
  intro h z hz
  have he := hy' z hz.nonneg
  rcases he with he | ⟨k,hk⟩
  · exact he
  change 0 < level (lengthGram y k) z at hk
  rw [lengthGram_shape y h] at hk
  exact (hk.not_ge (hz.cut k)).elim

def clipped (c : ℝ) (x : Six) (p : Param) :=
  √(discr x) / (max c (normSq x p))^2

theorem clipped_cont {c : ℝ} (hc : 0 < c) : Continuous (Function.uncurry (clipped c)) := by
  have hd : Continuous discr := by unfold discr Local.disc CFMP7.Gram.delta; fun_prop
  exact (hd.comp continuous_fst).sqrt.div ((continuous_const.max normSq_cont).pow 2)
    (fun p => (sq_pos_of_pos (hc.trans_le (le_max_left _ _))).ne')

theorem clipped_eq {c : ℝ} {x : Six} {p : Param} (h : c < normSq x p) :
    clipped c x p = raw (lengthGram x) p := by
  rw [clipped,max_eq_right h.le,raw,gram_det,neg_neg]; rfl

set_option maxHeartbeats 450000 in
theorem volume_diff {x y : Six} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {c : ℝ} (hc : 0 < c)
    (h1 : ∀ p ∈ region (shape x hx), c < normSq y p)
    (h2 : ∀ p ∈ region (shape y hy), c < normSq y p) :
    blockVolume y =
      (∫ p in region (shape x hx), raw (lengthGram y) p) +
      ∑ k, signCut k * (∫ u in base, ∫ z in
        high (shape x hx) k u..high (shape y hy) k u, clipped c y (line (coordinate k) u z)) := by
  let A := shape x hx
  let B := shape y hy
  have hf := (clipped_cont hc).comp (show Continuous (fun z : Param => (y,z)) from continuous_const.prodMk continuous_id)
  change Continuous (fun z : Param => clipped c y z) at hf
  have he : blockVolume y = ∫ p in region B, clipped c y p := by
    rw [blockVolume,dif_pos hy]
    exact setIntegral_congr_fun (region_compact B).measurableSet (fun p hp => by
      rw [clipped_eq (h2 p hp), lengthGram_shape y hy, raw_eq])
  have hg : (∫ p in region A, raw (lengthGram y) p) = ∫ p in region A, clipped c y p :=
    setIntegral_congr_fun (region_compact A).measurableSet fun p hp => (clipped_eq (h1 p hp)).symm
  rw [he,hg,retain_integral A hf,retain_integral B hf]
  conv_rhs => rhs; arg 2; ext k; rw [← shell_mass A B k hf]
  rw [Finset.sum_sub_distrib]
  ring

end CFMPA.Density.Flux
