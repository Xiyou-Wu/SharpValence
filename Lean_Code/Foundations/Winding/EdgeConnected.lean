import Lean_Code.Foundations.Winding.EdgePuncture

/-! R2. The edge link is connected, directly from the topological ball
assumption, for boundary and interior edges alike. -/
namespace CFMP7.Winding.Puncture
open Real Ball Set Filter
open scoped Topology Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z w : V} {f : V → ℝ}

def Compatible (D : Ball.Complex V) (x y : V) (f : V → ℝ) :=
  ∀ t ∈ D.blocks, contains t x y → ∀ i ∈ Set.range t, i ≠ x → i ≠ y →
    ∀ j ∈ Set.range t, j ≠ x → j ≠ y → f i = f j

theorem isolated (hz : face D x y z) (hx : f x = 0) (hy : f y = 0)
    (hn : ∀ i, i ≠ x → i ≠ y → f i ≠ 0) (hc : Compatible D x y f) :
    ∀ᶠ u in 𝓝 (center hz), u ≠ center hz → detector x y f u ≠ 0 := by
  have hv (i : V) : Continuous (fun u : ↥(body D) => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have h1 : 0 < (center hz).val x := by simp [center,mid,point,hz.1]
  have h2 : 0 < (center hz).val y := by simp [center,mid,point,hz.1.symm]
  filter_upwards [(hv x).continuousAt.eventually (lt_mem_nhds h1),
    (hv y).continuousAt.eventually (lt_mem_nhds h2)] with u hux huy
  intro hne he
  have hre : u.val x - u.val y = 0 := congrArg Complex.re he
  have him : ∑ i, u.val i * f i = 0 := congrArg Complex.im he
  obtain ⟨hu,hs,t,ht,hv'⟩ := u.property
  have ho : contains t x y := ⟨hv' x hux.ne',hv' y huy.ne'⟩
  have hoff (i : V) (hix : i ≠ x) (hiy : i ≠ y) : u.val i = 0 := by
    by_contra hi
    have hu' : 0 < u.val i := lt_of_le_of_ne (hu i) (Ne.symm hi)
    have hpos : 0 < ∑ j, u.val j * f j * f i := by
      apply Finset.sum_pos'
      · intro j _
        by_cases hj : u.val j = 0
        · simp [hj]
        by_cases hjx : j = x
        · simp [hjx,hx]
        by_cases hjy : j = y
        · simp [hjy,hy]
        rw [hc _ ht ho _ (hv' _ hj) hjx hjy _ (hv' _ hi) hix hiy,mul_assoc]
        exact mul_nonneg (hu _) (mul_self_nonneg _)
      refine ⟨i,Finset.mem_univ _,?_⟩
      rw [mul_assoc,← pow_two]
      exact mul_pos hu' (sq_pos_of_ne_zero (hn _ hix hiy))
    rw [← Finset.sum_mul,him,zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hh : u.val = point x y x (u.val x) (u.val y) 0 := by
    funext i
    by_cases hix : i = x
    · simp [hix,point,hz.1]
    by_cases hiy : i = y
    · simp [hiy,point,hz.1.symm]
    simp [hoff i hix hiy,point,hix,hiy]
  have hsum : u.val x + u.val y = 1 := by
    rw [hh] at hs
    simpa [point,Finset.sum_add_distrib] using hs
  have hx' : u.val x = 1/2 := by linarith
  have hy' : u.val y = 1/2 := by linarith
  rw [hx',hy'] at hh
  exact hne (Subtype.ext hh)

theorem connected (h : Qualified D) (hz : face D x y z) (hw : face D x y w)
    (P : V → Prop) (hp : P z)
    (step : ∀ t ∈ D.blocks, contains t x y → ∀ i ∈ Set.range t, i ≠ x → i ≠ y →
      ∀ j ∈ Set.range t, j ≠ x → j ≠ y → P i → P j) : P w := by
  by_contra hn
  let f (i : V) : ℝ := if i = x ∨ i = y then 0 else if P i then 1 else -1
  have hx : f x = 0 := by simp [f]
  have hy : f y = 0 := by simp [f]
  have h1 : f z = 1 := by simp [f,hz.2.1.symm,hz.2.2.1.symm,hp]
  have h2 : f w = -1 := by simp [f,hw.2.1.symm,hw.2.2.1.symm,hn]
  have hf (i : V) (hi : i ≠ x) (hj : i ≠ y) : f i ≠ 0 := by
    by_cases h : P i <;> simp [f,hi,hj,h]
  have hc : Compatible D x y f := by
    intro t ht he i hi hi1 hi2 j hj hj1 hj2
    have heq : P i ↔ P j := ⟨step t ht he i hi hi1 hi2 j hj hj1 hj2,
      step t ht he j hj hj1 hj2 i hi hi1 hi2⟩
    simp [f,hi1,hi2,hj1,hj2,heq]
  exact edge_obstruction h hz hw hx hy h1 h2 (isolated hz hx hy hf hc)

end
end CFMP7.Winding.Puncture
