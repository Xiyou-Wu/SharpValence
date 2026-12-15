import Lean_Code.Proofs.Volume.Mixed
import Lean_Code.Proofs.Volume.Trig
import Lean_Code.Proofs.Volume.Model

/-! R2 §10, qua:local from the Schläfli / inverse Gram formulas.
This module treats F = -2V as an input with the stated differential data.
It does not identify F with a hyperbolic measure. -/
noncomputable section
namespace CFMPA.Volume
open Real Set

def cOf (s : ℝ) := (s/2)^2

theorem cOf_z {t : ℝ} (ht : t ∈ range7) : cOf (z t) = cos t := by
  unfold cOf z
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sq_sqrt (by linarith [cos_bound ht])]

def baseZ := z (2*π/7)

theorem baseZ_pos : 0 < baseZ := by
  unfold baseZ z
  have hc : 0 < cos (2*π/7) := by linarith [cos7]
  positivity

theorem z_box {t : ℝ} (ht : t ∈ range7) : z t ∈ Icc baseZ 2 := by
  have hc := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos]) ht.2
  unfold baseZ z
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num)
  · linarith [Real.sqrt_le_sqrt (cos_le_one t), Real.sqrt_one]

theorem cOf_mono {s t : ℝ} (hs : baseZ ≤ s) (h : s ≤ t) : cOf s ≤ cOf t :=
  pow_le_pow_left₀ (by linarith [baseZ_pos]) (by linarith) 2

theorem cOf_bounds {s : ℝ} (hs : s ∈ Icc baseZ 2) : 28/45 ≤ cOf s ∧ cOf s ≤ 1 := by
  have hb : (2*π/7) ∈ range7 := ⟨by positivity,le_rfl⟩
  have hl := cOf_mono (le_refl baseZ) hs.1
  unfold baseZ at hl
  rw [cOf_z hb] at hl
  exact ⟨cos7.le.trans hl,(cOf_mono hs.1 hs.2).trans (by norm_num [cOf])⟩

/-- At extremal pairs, relabel the lower and upper coordinate to slots 0 and
1 (adjacent) or 0 and 5 (opposite), preserving the opposite-pair matching. -/
def GramMixed (H : I → I → Six → ℝ) : Prop :=
  ∀ x ∈ Box baseZ 2, ∀ i j, Extreme x i j →
    ∃ r : Equiv.Perm I, (∀ l m, (r l).val + (r m).val = 5 ↔ l.val + m.val = 5) ∧ r 0 = j ∧
      let c := fun l => cOf (x (r l))
      let d := detC (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
      if i.val + j.val = 5 then r 5 = i ∧ H i j x = -(√(c 0*c 5)/√d)
      else r 1 = i ∧ H i j x = √(c 0*c 1)/√d * cof (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)

theorem extremal_bounds {H : I → I → Six → ℝ} (h : GramMixed H)
    (x : Six) (hx : x ∈ Box baseZ 2) (i j : I) (he : Extreme x i j) :
    weights i j ≤ H i j x := by
  obtain ⟨r,_,rj,hr⟩ := h x hx i j he
  have hi (l : I) := cOf_bounds (hx (r l))
  have hl (l : I) : cOf (x (r 0)) ≤ cOf (x (r l)) := by
    rw [rj]
    exact cOf_mono (hx j).1 (he.2.2 _)
  unfold weights
  dsimp only at hr
  split_ifs at hr ⊢
  · rw [hr.2]
    exact mixed_opposite (hi 0).1 (hl 5) (hl 1) (hl 2) (hl 3) (hl 4) (hi 5).2 (hi 1).2 (hi 2).2
  · rw [hr.2]
    exact mixed_adjacent (hi 0).1 (hl 1) (hl 2) (hl 3) (hl 4) (hl 5)
      (hi 1).2 (hi 2).2 (hi 3).2 (hi 4).2 (hi 5).2

theorem z_pair_bounds {β : Six} (hβ : ∀ i, β i ∈ range7) :
    Ua (fun i => β i ^ 2) ≤ 4 * Ua (z ∘ β) ∧ 3 * Uo (z ∘ β) ≤ Uo (fun i => β i ^ 2) := by
  have h (i j : I) := z_dist (hβ i) (hβ j)
  unfold Ua Uo adj opp
  simp only [Function.comp_apply]
  constructor
  · linarith only [(h 0 1).1,(h 0 2).1,(h 0 3).1,(h 0 4).1,(h 1 2).1,(h 1 3).1,
      (h 1 5).1,(h 2 4).1,(h 2 5).1,(h 3 4).1,(h 3 5).1,(h 4 5).1]
  · linarith only [(h 0 5).2,(h 1 4).2,(h 2 3).2]

def vol (F : Six → ℝ) (β : Six) := -F (z ∘ β)/2

def regular (F : Six → ℝ) (t : ℝ) := vol F (diag t)

theorem local300 {F : Six → ℝ} {G : I → Six → ℝ} {H : I → I → Six → ℝ}
    (df : DAlong baseZ 2 F G) (dg : ∀ i, DAlong baseZ 2 (G i) (H i))
    (hm : GramMixed H)
    (hs : ∀ t ∈ Icc baseZ 2, ∀ i j, G i (diag t) = G j (diag t))
    {β : Six} (hβ : ∀ i, β i ∈ range7) :
    let gap := vol F β - (∑ i, regular F (β i))/6
    D (fun i => β i ^ 2) / 300 ≤ gap ∧
      (gap = D (fun i => β i ^ 2) / 300 ↔ ∀ i j, β i = β j) := by
  have h := clip_model weights weights_symm df dg (extremal_bounds hm) hs
    (x := z ∘ β) (fun i => z_box (hβ i))
  rw [weights_model] at h
  have hc : (21/100 * Ua (z ∘ β) - 44/125 * Uo (z ∘ β))/4 ≤
      vol F β - (∑ i, regular F (β i))/6 := by
    change _ ≤ -F (z ∘ β)/2 - (∑ i, -F (diag ((z ∘ β) i))/2)/6
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
    linarith only [h]
  obtain ⟨hl,he⟩ := compare300 hc (z_pair_bounds hβ).1 (z_pair_bounds hβ).2
  refine ⟨hl, fun eq i j => ?_, fun hconst => ?_⟩
  · have p := he eq i j
    nlinarith only [p,(hβ i).1,(hβ j).1]
  · have hd := (D_zero_iff (fun i => β i ^ 2)).mpr (fun i j => congrArg (·^2) (hconst i j))
    have heq : β = diag (β 0) := funext (fun i => hconst i 0)
    rw [hd,heq]
    simp [diag,regular,vol]

end CFMPA.Volume
