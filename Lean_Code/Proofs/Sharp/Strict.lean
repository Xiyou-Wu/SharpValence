import Lean_Code.Proofs.Sharp.Transfer

/-! Any one-vertex gluing with minimum degree six and some higher
valence admits a strict angle structure. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Realization CFMP7.Spec Filter Topology
open scoped Classical

variable {T : Type} [Fintype T] (P : Pairing T)

def Strict (a : Angles T) : Prop :=
  (∀ s, 0 < a s) ∧ (∀ e, ∑ s ∈ slots P e, a s = 2 * Real.pi) ∧
  ∀ x, ∑ s ∈ star x, a s < Real.pi

theorem star_card (x : Corner T) : (star x).card = 3 := by
  let S (v : Idx) := Finset.univ.filter fun i : Fin 6 =>
    v = (Slot.endpoints i).1 ∨ v = (Slot.endpoints i).2
  have num : ∀ v, (S v).card = 3 := by
    unfold S
    decide
  have eq : star x = (S x.2).image (fun i => (x.1,i)) := by
    ext ⟨u,i⟩
    simp [star, touches, S, and_comm, eq_comm]
  rw [eq, Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h), num]

theorem strictify (ho : OneVertex P) (a : Angles T) (ha : ∀ s, 0 < a s)
    (he : ∀ e, ∑ s ∈ slots P e, a s = 2 * Real.pi)
    (hw : ∀ x, ∑ s ∈ star x, a s ≤ Real.pi)
    (x : Corner T) (hx : ∑ s ∈ star x, a s < Real.pi) :
    ∃ b, Strict P b := by
  choose d hd hz using (fun y => show ∃ d : Angles T,
      (∀ e, ∑ s ∈ slots P e, d s = 0) ∧
      ∀ z, ∑ s ∈ star z, d s = 2 * impulse x z - 2 * impulse y z from
    transfer P (ho x y))
  let D : Angles T := fun s => ∑ y, d y s
  have hD (e : Edge P) : ∑ s ∈ slots P e, D s = 0 := by
    dsimp [D]
    rw [Finset.sum_comm]
    simp [hd]
  have hD' (z : Corner T) (ne : z ≠ x) : ∑ s ∈ star z, D s = -2 := by
    dsimp [D]
    rw [Finset.sum_comm]
    simp [hz, impulse, ne]
  let b (r : ℝ) : Angles T := fun s => a s + r * D s
  have hsum (r : ℝ) (S : Finset (SlotAt T)) :
      ∑ s ∈ S, b r s = ∑ s ∈ S, a s + r * ∑ s ∈ S, D s := by
    simp only [b, Finset.sum_add_distrib, Finset.mul_sum]
  have pos : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s, 0 < b r s := by
    apply eventually_all.mpr
    intro s
    exact (show Continuous (fun r => b r s) by unfold b; fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa [b] using ha s))
  have small : ∀ᶠ r in 𝓝 (0 : ℝ), ∑ s ∈ star x, b r s < Real.pi := by
    have hc : Continuous (fun r => ∑ s ∈ star x, b r s) := by
      unfold b
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [b] using hx))
  obtain ⟨r, hr, hp, hs⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    ((pos.and small).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨b r, hp, fun e => ?_, fun z => ?_⟩
  · rw [hsum, he, hD, mul_zero, add_zero]
  · by_cases ne : z = x
    · exact ne.symm ▸ hs
    · rw [hsum, hD' z ne]
      change 0 < r at hr
      linarith [hw z]

def uniform (s : SlotAt T) : ℝ := 2 * Real.pi / degree P (read P s)

theorem strict_of_one_vertex (ho : OneVertex P) (h6 : ∀ e, 6 ≤ degree P e)
    (h7 : ∃ e, 7 ≤ degree P e) : ∃ a, Strict P a := by
  have hle (s : SlotAt T) : uniform P s ≤ Real.pi / 3 := by
    have hd : (6 : ℝ) ≤ degree P (read P s) := by exact_mod_cast h6 _
    apply (div_le_iff₀ (by linarith : 0 < (degree P (read P s) : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hs (x : Corner T) : ∑ _s ∈ star x, (Real.pi / 3) = Real.pi := by
    rw [Finset.sum_const, star_card, nsmul_eq_mul]
    norm_num
    ring
  obtain ⟨e,he⟩ := h7
  obtain ⟨s,rfl⟩ := onto P e
  let x : Corner T := (s.1, (Slot.endpoints s.2).1)
  apply strictify P ho (uniform P) _ _ _ x
  · rw [← hs x]
    apply Finset.sum_lt_sum (fun t _ => hle t)
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inl rfl⟩, ?_⟩
    have hd : (7 : ℝ) ≤ degree P (read P s) := by exact_mod_cast he
    apply (div_lt_iff₀ (by linarith : 0 < (degree P (read P s) : ℝ))).mpr
    nlinarith [Real.pi_pos]
  · intro s
    exact div_pos (by positivity) (by exact_mod_cast degree_pos P (read P s))
  · intro e
    have hcard : (0 : ℝ) < (slots P e).card := by exact_mod_cast degree_pos P e
    calc
      _ = ∑ _s ∈ slots P e, 2 * Real.pi / (slots P e).card := by
        apply Finset.sum_congr rfl
        intro s hs
        unfold uniform
        rw [(Finset.mem_filter.mp hs).2]
        rfl
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard)]
  · intro z
    rw [← hs z]
    exact Finset.sum_le_sum (fun t _ => hle t)

end CFMPA.Sharp
