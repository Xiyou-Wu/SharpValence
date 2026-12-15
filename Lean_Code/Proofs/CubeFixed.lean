import Lean_Code.Proofs.CubeDegree

/-! A bounded continuous map into the open three-dimensional cube
has a fixed point. On a sufficiently fine lattice, absence of fixed
points would force every cell to have zero charge. -/
noncomputable section
namespace CFMPA.Brouwer
open Set Metric

def coord (R : ℝ) (n i : ℕ) := -R + (2*R/n)*i
def atGrid (R : ℝ) (n : ℕ) : Grid :=
  fun i j k => ![coord R n i,coord R n j,coord R n k]
def paint (f : C → C) (x : C) : C := fun r => if x r ≤ f x r then 0 else 1
def box (R : ℝ) : Set C := Icc (fun _ => -R) (fun _ => R)

variable {R : ℝ} {n : ℕ} {f : C → C}

theorem coord_top (R : ℝ) (hn : 0 < n) : coord R n n = R := by
  rw [coord,div_mul_cancel₀ _ (by positivity)]
  ring

theorem grid_mem (hr : 0 < R) (hn : 0 < n) {i j k : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) : atGrid R n i j k ∈ box R := by
  have H (l : ℕ) (hl : l ≤ n) : -R ≤ coord R n l ∧ coord R n l ≤ R := by
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    apply le_trans _ (coord_top R hn).le
    simp only [coord]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)) _
  constructor <;> intro r <;> fin_cases r
  · exact (H i hi).1
  · exact (H j hj).1
  · exact (H k hk).1
  · exact (H i hi).2
  · exact (H j hj).2
  · exact (H k hk).2

theorem grid_near (hr : 0 < R) (hn : 0 < n) {d : ℝ} (hd : 2*R/n < d)
    {i j k u v w : ℕ} (hi : u = i ∨ u = i+1) (hj : v = j ∨ v = j+1)
    (hk : w = k ∨ w = k+1) :
    dist (atGrid R n i j k) (atGrid R n u v w) < d := by
  have hp := lt_trans (show 0 < 2*R/(n:ℝ) by positivity) hd
  have H (a b : ℕ) (h : b = a ∨ b = a+1) : dist (coord R n a) (coord R n b) < d := by
    rcases h with rfl|rfl
    · simpa using hp
    rw [Real.dist_eq,coord,coord,Nat.cast_add,Nat.cast_one,abs_lt]
    constructor <;> linarith [show 0 < 2*R/(n:ℝ) by positivity]
  apply (dist_pi_lt_iff hp).mpr
  intro r
  fin_cases r
  · exact H i u hi
  · exact H j v hj
  · exact H k w hk

theorem sides_grid (hn : 0 < n) (hb : ∀ p r, |f p r| < R) :
    Sides (fun i j k => paint f (atGrid R n i j k)) n := by
  have low (p : C) (r) (e : p r = -R) : paint f p r = 0 :=
    if_pos (e.trans_le (abs_lt.mp (hb p r)).1.le)
  have high (p : C) (r) (e : p r = R) : paint f p r = 1 :=
    if_neg (not_le_of_gt ((abs_lt.mp (hb p r)).2.trans_eq e.symm))
  constructor
  · intro j k; exact low _ _ (by change coord R n 0 = -R; simp [coord])
  · intro j k; exact high _ _ (coord_top R hn)
  · intro i k; exact low _ _ (by change coord R n 0 = -R; simp [coord])
  · intro i k; exact high _ _ (coord_top R hn)
  · intro i j; exact low _ _ (by change coord R n 0 = -R; simp [coord])
  · intro i j; exact high _ _ (coord_top R hn)

theorem paint_stable (p q : C) (r : Fin 3) {ε : ℝ}
    (hr : ε ≤ dist (p r) (f p r))
    (h : dist ((p-f p) r) ((q-f q) r) < ε) : paint f q r = paint f p r := by
  simp only [Real.dist_eq,Pi.sub_apply] at h hr
  rw [abs_lt] at h
  unfold paint
  split_ifs with hq hp hp
  · rfl
  · rw [abs_of_pos (by linarith : 0 < p r - f p r)] at hr
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hp)] at hr
    linarith
  rfl

theorem fixed_box (hr : 0 < R) (hc : Continuous f) (hb : ∀ p r, |f p r| < R) :
    ∃ p, f p = p := by
  by_contra! h
  have hk : IsCompact (box R) := isCompact_Icc
  have he : (box R).Nonempty :=
    ⟨0,fun _ => neg_nonpos.mpr hr.le,fun _ => hr.le⟩
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn he (continuous_id.dist hc).continuousOn
  let ε := dist x (f x)
  have hε : 0 < ε := dist_pos.mpr (Ne.symm (h x))
  obtain ⟨d,hd,hu⟩ := uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous (continuous_id.sub hc).continuousOn) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R/d)
  have hn' : 0 < n := by exact_mod_cast (lt_trans (show 0 < 2*R/d by positivity) hn)
  have hm : 2*R/n < d := by
    rw [div_lt_iff₀ (by positivity),mul_comm d]
    exact (div_lt_iff₀ hd).mp hn
  let q := fun i j k => paint f (atGrid R n i j k)
  have hz : total n (charge q) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk'
    simp only [Finset.mem_range] at hi hj hk'
    let p := atGrid R n i j k
    have hp : p ∈ box R := grid_mem hr hn' hi.le hj.le hk'.le
    have hm' : ε ≤ dist p (f p) := hmin hp
    rw [← not_lt,dist_pi_lt_iff hε] at hm'
    push Not at hm'
    obtain ⟨r,hrr⟩ := hm'
    have H (a b c : ℕ) (ha : a = i ∨ a = i+1) (hb : b = j ∨ b = j+1)
        (hc : c = k ∨ c = k+1) : q a b c r = q i j k r := by
      have hh := grid_mem hr hn' (i := a) (j := b) (k := c) (by omega) (by omega) (by omega)
      exact paint_stable p _ r hrr ((dist_pi_lt_iff hε).mp
        (hu p hp _ hh (grid_near hr hn' hm ha hb hc)) r)
    exact const_div (q i j k) (q (i+1) j k) (q i (j+1) k) (q (i+1) (j+1) k)
      (q i j (k+1)) (q (i+1) j (k+1)) (q i (j+1) (k+1)) (q (i+1) (j+1) (k+1)) r
      (H _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
      (H _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
      (H _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
      (H _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))
      (H _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))
      (H _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
      (H _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
  exact zero_ne_one (hz.symm.trans (total_charge q n (sides_grid hn' hb)))
end CFMPA.Brouwer
