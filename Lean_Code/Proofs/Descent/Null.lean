import Lean_Code.Proofs.Descent.Flux

/-! Intersections of distinct supporting planes project to null sets. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

theorem point_onto {x : Vec} (h : ∑ i, x i = 1) : ∃ p, point p = x := by
  refine ⟨![x 1,x 2,x 3],?_⟩
  ext i
  fin_cases i
  · simp [Fin.sum_univ_succ] at h
    change 1 - x 1 - x 2 - x 3 = x 0
    linarith
  all_goals rfl

theorem on_one (A : Realization.Gram) {w v : Wall} (hne : w ≠ v) :
    ∃ p, level (normal A w) p = 0 ∧ level (normal A v) p ≠ 0 := by
  have another (k : Idx) : ∃ l : Idx, k ≠ l := by fin_cases k <;> decide
  rcases w with k|k <;> rcases v with l|l
  · have h : k ≠ l := by intro e; exact hne (congrArg Sum.inl e)
    obtain ⟨p,hp⟩ := point_onto (x := Pi.single l 1) (by simp)
    exact ⟨p,by simp [hp,h],by simp [hp]⟩
  · obtain ⟨j,hj⟩ := another k
    obtain ⟨p,hp⟩ := point_onto (x := Pi.single j 1) (by simp)
    refine ⟨p,by simp [hp,hj],?_⟩
    simp [hp,row,Pi.single_apply]
    by_cases h : l = j
    · simp [h,A.diag]
    linarith [A.off l j h]
  · obtain ⟨j,hj,h⟩ : ∃ j : Idx, k ≠ j ∧ (l = k ∨ l = j) := by
      by_cases h : k = l
      · obtain ⟨j,ne⟩ := another k
        exact ⟨j,ne,.inl h.symm⟩
      exact ⟨l,h,.inr rfl⟩
    obtain ⟨b,e⟩ := corner_mem A hj
    obtain ⟨p,hp⟩ := point_onto b.total
    refine ⟨p,by rw [level_cut,hp,e],?_⟩
    have hc : 0 < edge A k j := lt_trans zero_lt_one (edge_gt_one A hj)
    rcases h with rfl|rfl <;> simp only [level_side,hp,neg_ne_zero,corner,scale,ray] <;>
      split_ifs <;> positivity
  · have h : k ≠ l := by intro e; exact hne (congrArg Sum.inr e)
    obtain ⟨j,hj⟩ := another k
    obtain ⟨b,e⟩ := corner_mem A hj
    obtain ⟨p,hp⟩ := point_onto b.total
    exact ⟨p,by rw [level_cut,hp,e],by rw [level_cut,hp]; exact disjoint_cuts b h e⟩

theorem level_affine (b : Vec) (c : ℝ) (x y z : Param) :
    level b (c • (x-y) + z) = c * (level b x - level b y) + level b z := by
  simp only [level_eq,Fin.sum_univ_succ,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem graph_affine (b : Vec) (i : Fin 3) (c : ℝ) (x y z : Slice) :
    graph b i (c • (x-y) + z) = c • (graph b i x - graph b i y) + graph b i z := by
  ext k
  refine i.succAboveCases ?_ (fun j => ?_) k
  · simp only [graph,line_i,height,Fin.sum_univ_succ,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,div_eq_mul_inv]
    ring
  · simp only [graph,line_other,Pi.add_apply,Pi.smul_apply,Pi.sub_apply]

def intersection (b d : Vec) (i : Fin 3) : AffineSubspace ℝ Slice where
  carrier := {y | level d (graph b i y) = 0}
  smul_vsub_vadd_mem c x y z hx hy hz := by
    change level d (graph b i (c • (x-y) + z)) = 0
    rw [graph_affine,level_affine,hx,hy,hz]
    ring

theorem unique_hit (A : Realization.Gram) (i : Fin 3) :
    ∀ᵐ y : Slice, ∀ w v : Wall, w ≠ v → grad (normal A w) i ≠ 0 →
      level (normal A v) (graph (normal A w) i y) ≠ 0 := by
  apply eventually_all.mpr
  intro w
  apply eventually_all.mpr
  intro v
  by_cases h : w ≠ v ∧ grad (normal A w) i ≠ 0
  · have hne : intersection (normal A w) (normal A v) i ≠ ⊤ := by
      intro he
      obtain ⟨p,hp,hq⟩ := on_one A h.1
      have hy : drop i p ∈ intersection (normal A w) (normal A v) i := by rw [he]; trivial
      change level (normal A v) (graph (normal A w) i (drop i p)) = 0 at hy
      rw [graph_drop h.2 hp] at hy
      exact hq hy
    have ae : ∀ᵐ y : Slice, y ∉ intersection (normal A w) (normal A v) i :=
      ae_iff.mpr (by simpa using Measure.addHaar_affineSubspace MeasureTheory.volume _ hne)
    exact ae.mono fun _ hy _ _ => hy
  exact Eventually.of_forall fun _ h1 h2 => (h ⟨h1,h2⟩).elim

end CFMPA.Density.Flux
