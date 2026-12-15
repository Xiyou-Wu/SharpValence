import Lean_Code.Foundations.Descent.WallCaps

/-! R1 §7. A convex Klein domain lying uniformly near pairs of separated
supporting planes has zero two-dimensional content at infinity. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

variable {I : Type} {K : Set H}

/-- Quantitative hypothesis obtained from any developed block containing x.
The gap is needed only for a pair of its planes, not for arbitrary walls. -/
def Nearby (K : Set H) (n : I → V4) (D c : ℝ) : Prop :=
  ∀ x ∈ K, ∃ i j, lorentz (n i) (n j) ≤ -1-c ∧
    lorentz (n i) x.val ∈ Set.Icc (-D) 0 ∧ lorentz (n j) x.val ∈ Set.Icc (-D) 0

theorem null_of_nearby (hk : Convex ℝ (klein '' K)) (n : I → V4)
    (hn : ∀ i, lorentz (n i) (n i) = 1)
    (sep : ∀ i j, i ≠ j → lorentz (n i) (n j) ≤ -1)
    {D c : ℝ} (hd : 0 < D) (hc : 0 < c) (near : Nearby K n D c) :
    NullAtInfinity K := by
  apply null_of_separated (fun i => pole (n i)) (fun i => 1/size (n i))
    (fun i => pole_unit (hn i)) (fun i => one_div_pos.mpr (size_pos _))
    (fun i => one_div_le_one_div_of_le one_pos (size_one (n i)) |>.trans (by norm_num))
    (fun i j h => pole_sep (hn i) (hn j) (sep i j h))
    (C := 4 + 2*(D+1)^2) (by positivity)
  intro u hu δ hδ
  obtain ⟨x,hx,ht,h1,h2⟩ := ideal_ray hk hu (T := (8*D*(1/δ))/(2*c)) (by positivity)
  obtain ⟨i,j,hij,hi,hj⟩ := near x hx
  have sq : lorentz (n i+n j) (n i+n j) ≤ -(2*c) := by
    rw [lorentz_add,lorentz_swap (n i) _,lorentz_swap (n j) _,lorentz_add,
      lorentz_add,hn,hn,lorentz_swap (n j) (n i)]
    linarith
  have bd : 2*c*x.val 0 ≤ 2*(2*D)*(n i+n j) 0 := by
    apply large_time x (by positivity) sq
    · rw [lorentz_add]; linarith [hi.2,hj.2]
    · rw [lorentz_add]; linarith [hi.1,hj.1]
  rw [Pi.add_apply] at bd
  have big : 1/δ < n i 0 ∨ 1/δ < n j 0 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2*c)] at ht
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) hd.le]
  have finish (a : I) (ha : lorentz (n a) x.val ∈ Set.Icc (-D) 0)
      (hb : 1/δ < n a 0) : 1/size (n a) < δ ∧
        chordSq u (pole (n a)) < ((4+2*(D+1)^2)*(1/size (n a)))^2 := by
    constructor
    · rw [div_lt_iff₀ (size_pos _),mul_comm]
      exact (div_lt_iff₀ hδ).mp (hb.trans (size_gt _))
    · exact pole_close hd.le (hn a) ((one_div_pos.mpr hδ).trans hb) hu.2 h1 h2
        (abs_le.mpr ⟨ha.1,ha.2.trans hd.le⟩)
  rcases big with h|h
  · exact ⟨i,finish i hi h⟩
  · exact ⟨j,finish j hj h⟩

end
end CFMP7.Descent.Rigidity
