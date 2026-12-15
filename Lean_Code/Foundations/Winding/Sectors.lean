import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Linarith

/-! R1 §5. A cyclic list of positive sectors with disjoint projected
open arcs makes exactly one turn. No uniform sector size is assumed. -/
namespace CFMP7.Winding
open Real Finset
noncomputable section
variable {k : ℕ}

def before (θ : Fin k → ℝ) (i : Fin k) := ∑ j ∈ univ.filter (fun j => j < i), θ j

def SectorInjective (θ : Fin k → ℝ) :=
  ∀ i j α β, α ∈ Set.Ioo 0 (θ i) → β ∈ Set.Ioo 0 (θ j) →
    ((before θ i + α : ℝ) : Angle) = ((before θ j + β : ℝ) : Angle) → i = j ∧ α = β

private def cut (θ : Fin k → ℝ) (m : ℕ) := ∑ j ∈ univ.filter (fun j => j.val < m), θ j

private theorem cut_step (θ : Fin k → ℝ) (m : ℕ) (hm : m < k) :
    cut θ (m + 1) = cut θ m + θ ⟨m, hm⟩ := by
  have he : univ.filter (fun j : Fin k => j.val < m+1) =
      insert ⟨m,hm⟩ (univ.filter fun j : Fin k => j.val < m) := by
    ext j
    simp [Fin.ext_iff]
    omega
  unfold cut
  rw [he, sum_insert (by simp), add_comm]

/-- At every level below the total, there is a sector immediately to the right,
even if the level is itself a sector boundary. -/
theorem right_sector (θ : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) (ht : r < ∑ i, θ i) :
    ∃ i, before θ i ≤ r ∧ r < before θ i + θ i := by
  have h : ∀ m, m ≤ k → r < cut θ m → ∃ i, before θ i ≤ r ∧ r < before θ i + θ i := by
    intro m
    induction m with
    | zero =>
      intro _ h0
      simp [cut] at h0
      exact False.elim (hr.not_gt h0)
    | succ m ih =>
      intro hm h1
      by_cases hc : r < cut θ m
      · exact ih (by omega) hc
      · have hk : m < k := by omega
        rw [cut_step θ m hk] at h1
        exact ⟨⟨m,hk⟩, le_of_not_gt hc, h1⟩
  apply h k le_rfl
  simpa [cut, Fin.isLt] using ht

theorem sector_upper (θ : Fin k → ℝ) (hk : 0 < k) (hp : ∀ i, 0 < θ i)
    (hd : SectorInjective θ) : ∑ i, θ i ≤ 2 * π := by
  by_contra! h
  obtain ⟨i,hl,hr⟩ := right_sector θ (by positivity) h
  let j : Fin k := ⟨0,hk⟩
  have hz : before θ j = 0 := by simp [before, j, Fin.lt_def]
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (hp j) (sub_pos.mpr hr))
  obtain ⟨haj,hai⟩ := lt_min_iff.mp ha'
  let b := 2 * π + a - before θ i
  have hb : b ∈ Set.Ioo 0 (θ i) := by unfold b; constructor <;> linarith
  have he : ((before θ i + b : ℝ) : Angle) = ((before θ j + a : ℝ) : Angle) := by
    rw [hz, zero_add]
    apply Angle.angle_eq_iff_two_pi_dvd_sub.mpr
    exact ⟨1, by rw [Int.cast_one]; unfold b; ring⟩
  obtain ⟨hij,hba⟩ := hd i j b a hb ⟨ha,haj⟩ he
  unfold b at hba
  rw [hij,hz] at hba
  linarith [pi_pos]

theorem sector_sum (θ : Fin k → ℝ) (hk : 0 < k) (hp : ∀ i, 0 < θ i)
    (hd : SectorInjective θ) (hc : ((∑ i, θ i : ℝ) : Angle) = 0) :
    ∑ i, θ i = 2 * π := by
  have hpos : 0 < ∑ i, θ i :=
    sum_pos (fun i _ => hp i) ⟨⟨0,hk⟩, mem_univ _⟩
  rw [← Angle.coe_zero] at hc
  obtain ⟨m,hm⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp hc
  rw [sub_zero] at hm
  have hmpos : 0 < (m : ℝ) :=
    pos_of_mul_pos_right (hm ▸ hpos) (by positivity : 0 ≤ 2 * π)
  have hm1 : (1 : ℝ) ≤ m := by
    have hm' : 0 < m := by exact_mod_cast hmpos
    exact_mod_cast (show 1 ≤ m by omega)
  exact le_antisymm (sector_upper θ hk hp hd)
    (by rw [hm]; exact le_mul_of_one_le_right (by positivity) hm1)

/-- For convex sectors one only needs to check *distinct* sectors for overlap. -/
theorem injective_of_disjoint {θ : Fin k → ℝ} (hb : ∀ i, θ i ≤ π)
    (hd : ∀ i j, i ≠ j → ∀ α ∈ Set.Ioo 0 (θ i), ∀ β ∈ Set.Ioo 0 (θ j),
      ((before θ i + α : ℝ) : Angle) ≠ ((before θ j + β : ℝ) : Angle)) :
    SectorInjective θ := by
  intro i j α β ha hb' he
  have hij : i = j := by by_contra h; exact hd i j h α ha β hb' he
  subst j
  rw [Angle.coe_add, Angle.coe_add, add_right_inj] at he
  have hu {x : ℝ} (hx : x ∈ Set.Ioo 0 (θ i)) : (x : Angle).toReal = x :=
    Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [hx.1, pi_pos], hx.2.le.trans (hb i)⟩
  exact ⟨rfl,(hu ha).symm.trans ((congrArg Angle.toReal he).trans (hu hb'))⟩

/-- A closed chain of projected directions supplies the modular closing condition. -/
theorem sector_loop {θ : Fin k → ℝ} (u : Fin (k+1) → Angle)
    (hstep : ∀ i : Fin k, u i.succ = u i.castSucc + (θ i : Angle))
    (hloop : u (Fin.last k) = u 0) : ((∑ i, θ i : ℝ) : Angle) = 0 := by
  have h (m : ℕ) (hm : m ≤ k) : u ⟨m, by omega⟩ = u 0 + (cut θ m : Angle) := by
    induction m with
    | zero => simp [cut]
    | succ m ih =>
      have hmk : m < k := by omega
      change u (Fin.succ ⟨m, hmk⟩) = _
      rw [hstep, cut_step θ _ hmk, Angle.coe_add, ← add_assoc]
      exact congrArg (· + (θ ⟨m, hmk⟩ : Angle)) (ih hmk.le)
  have he := h k le_rfl
  change u (Fin.last k) = _ at he
  rw [hloop, eq_comm, add_eq_left] at he
  simpa [cut, Fin.isLt] using he

theorem sector_sum_of_loop {θ : Fin k → ℝ} (hk : 0 < k)
    (hp : ∀ i, 0 < θ i) (hd : SectorInjective θ) (u : Fin (k+1) → Angle)
    (hstep : ∀ i : Fin k, u i.succ = u i.castSucc + (θ i : Angle))
    (hloop : u (Fin.last k) = u 0) :
    ∑ i, θ i = 2 * π :=
  sector_sum θ hk hp hd (sector_loop u hstep hloop)

end
end CFMP7.Winding
