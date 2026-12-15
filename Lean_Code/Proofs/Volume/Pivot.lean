import Lean_Code.Proofs.Descent.Plane
import Lean_Code.Proofs.Volume.Cross

/-! Simultaneous face constraints and the normalization of the edge chart. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory
open scoped Classical

theorem neighbor_zero {A : Realization.Gram} {w v : Wall} (hv : v ∈ neighbors w) :
    ∃ p, level (normal A w) p = 0 ∧ level (normal A v) p = 0 := by
  have third : ∀ a b : Fin 4, ∃ k, a ≠ k ∧ b ≠ k := by decide
  rw [neighbor_iff] at hv
  rcases w with i|i <;> rcases v with j|j <;> simp only [adjacent] at hv
  · obtain ⟨k,hi,hj⟩ := third i j
    obtain ⟨p,hp⟩ := point_onto (x:=Pi.single k 1) (by simp)
    exact ⟨p,by simp [hp,hi],by simp [hp,hj]⟩
  · obtain ⟨k,hi,hj⟩ := third i j
    obtain ⟨h,he⟩ := corner_mem A hj
    obtain ⟨p,hp⟩ := point_onto h.total
    exact ⟨p,by simp [hp,corner,scale,ray,hv,hi],by rw [level_cut,hp,he]⟩
  · obtain ⟨k,hi,hj⟩ := third i j
    obtain ⟨h,he⟩ := corner_mem A hi
    obtain ⟨p,hp⟩ := point_onto h.total
    exact ⟨p,by rw [level_cut,hp,he],by simp [hp,corner,scale,ray,hv.symm,hj]⟩

theorem edgePivot_ne {A : Realization.Gram} {w v : Wall} {i : Fin 3}
    (hi : grad (normal A w) i ≠ 0) (hv : v ∈ neighbors w) :
    planeGrad (normal A w) i (normal A v) (edgePivot (normal A w) i (normal A v)) ≠ 0 := by
  let b := normal A w
  let d := normal A v
  by_contra he
  have hz : ∀ k, planeGrad b i d k = 0 := by
    change planeGrad b i d (edgePivot b i d) = 0 at he
    unfold edgePivot at he
    split_ifs at he with h
    · contradiction
    · intro k
      fin_cases k
      · exact not_not.mp h
      · exact he
  have hne : w ≠ v := by
    intro h
    subst v
    rw [neighbor_iff] at hv
    cases w <;> simp [adjacent] at hv
  obtain ⟨p,hp,hp'⟩ := on_one A hne
  obtain ⟨q,hq,hq'⟩ := neighbor_zero (A:=A) hv
  have hconst (x : Param) (hx : level b x = 0) : level d x = level d (graph b i 0) := by
    calc
      _ = planeLevel b i d (drop i x) := by rw [planeLevel,graph_drop hi hx]
      _ = _ := by simp [planeLevel_eq,hz]
  exact hp' ((hconst p hp).trans ((hconst q hq).symm.trans hq'))

def residual (i : Fin 3) (k : Fin 2) := i.succAbove (k.succAbove 0)

theorem cross_abs {b : Vec} {i : Fin 3} (hi : grad b i ≠ 0) (d : Vec) (k : Fin 2) :
    |cross b d (residual i k)| = |grad b i| * |planeGrad b i d k| := by
  rw [← abs_mul,planeGrad,mul_sub,← mul_assoc,mul_div_cancel₀ _ hi]
  have h : ∀ i : Fin 3, ∀ k : Fin 2,
      |cross b d (residual i k)| =
      |grad b i * grad d (i.succAbove k) - grad d i * grad b (i.succAbove k)| := by
    intro j l
    fin_cases j <;> fin_cases l
    · change |grad b 0 * grad d 1 - grad b 1 * grad d 0| = |grad b 0 * grad d 1 - grad d 0 * grad b 1|
      apply abs_eq_abs.mpr
      left
      ring
    · change |grad b 2 * grad d 0 - grad b 0 * grad d 2| = |grad b 0 * grad d 2 - grad d 0 * grad b 2|
      apply abs_eq_abs.mpr
      right
      ring
    · change |grad b 0 * grad d 1 - grad b 1 * grad d 0| = |grad b 1 * grad d 0 - grad d 1 * grad b 0|
      apply abs_eq_abs.mpr
      right
      ring
    · change |grad b 1 * grad d 2 - grad b 2 * grad d 1| = |grad b 1 * grad d 2 - grad d 1 * grad b 2|
      apply abs_eq_abs.mpr
      left
      ring
    · change |grad b 2 * grad d 0 - grad b 0 * grad d 2| = |grad b 2 * grad d 0 - grad d 2 * grad b 0|
      apply abs_eq_abs.mpr
      left
      ring
    · change |grad b 1 * grad d 2 - grad b 2 * grad d 1| = |grad b 2 * grad d 1 - grad d 2 * grad b 1|
      apply abs_eq_abs.mpr
      right
      ring
  exact h i k

def curve (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2) (t : ℝ) :=
  graph b i (edgeGraph b i d k t)

theorem curve_chart {b d : Vec} {i : Fin 3} {k : Fin 2} (hi : grad b i ≠ 0)
    (hk : planeGrad b i d k ≠ 0) : edgeChart b d (residual i k) (curve b i d k) := by
  constructor
  · apply abs_ne_zero.mp
    rw [cross_abs hi]
    exact mul_ne_zero (abs_ne_zero.mpr hi) (abs_ne_zero.mpr hk)
  intro t
  exact ⟨by rw [curve,residual,graph,line_other,edgeGraph,axis_other],
    level_graph hi _,edge_zero hk _⟩

end CFMPA.Density.Flux
