import Lean_Code.Interfaces.Nine
import Lean_Code.Proofs.Tilt
import Lean_Code.Proofs.Sharp.Nine
import Lean_Code.Proofs.Global.Box
import Lean_Code.Proofs.Local.Spoke
import Lean_Code.MainTheorem

/-! R2 Lemma nine. Summing the two outgoing spokes per sector and
transporting the other half of the cost by a cyclic shift. -/
noncomputable section
namespace CFMPA.Nine
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Cover CFMPA.Cover.Ring
open Equiv Real Set

variable {T : Type} [Fintype T] (P : Pairing T) (X : Edge P → ℝ)

omit [Fintype T] in
theorem frame_over (e : Edge P) : ∃ w : Frame T, root P w = e := by
  obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
  let a := Equiv.ofBijective _ (Slot.order_bijective (Flags.pick i))
  have hi : Glue.index (a 0) (a 1) = i :=
    (by decide : ∀ i, Glue.index (Slot.order (Flags.pick i) 0) (Slot.order (Flags.pick i) 1) = i) i
  exact ⟨(t,a), congrArg (read P) (Prod.ext rfl hi)⟩

theorem no_saturation (h₁ : SectorBound) (h₂ : SpokeBound)
    (hp : ∀ e, 1 < X e) (hu : ∀ e, X e ≤ 2)
    (hf : NoFlip P) (hd : ∀ e, 9 ≤ degree P e) (ht : Subsolution P X)
    (e : Edge P) : X e < 2 := by
  classical
  refine (hu e).lt_of_ne ?_
  intro he
  obtain ⟨w,rfl⟩ := frame_over P e
  obtain ⟨hn,hs⟩ := central P X h₂ hp hu hd ht _ he
  let W := fun n : ℕ => (step P)^[n] w
  let F := outgoing P X
  let G := fun v => F (flip v)
  let A := fun v => dihedral P X (pos v)
  let S := Finset.range (degree P (root P w))
  have hw (n) : root P (W n) = root P w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show W (n+1) = step P (W n) from Function.iterate_succ_apply' _ _ _,root_step,ih]
  have hlow : ∀ n ∈ S, (76:ℝ)/100 ≤ F (W n) + G (step P (W n)) := by
    intro n _
    have h := pair_cost P X h₂ hp hu hf hd ht (W n) (by rwa [hw])
    have h' := pair_cost P X h₂ hp hu hf hd ht (rev (W n)) (by rwa [root_rev,hw])
    rw [walk_rev] at h'
    simp only [G,F,step,outgoing]
    rw [Ring.flip_flip _]
    linarith only [h,h']
  have hupp : ∀ n ∈ S, F (W n) + G (W n) ≤ 21/10 * 19 * (A (W n) - 6796/10000) := by
    intro n _
    exact total_cost P X h₁ hp hu (W n) (by rwa [hw])
      (hs _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw n⟩))
  have hsum : (∑ n ∈ S, A (W n)) ≤ 2*π := by
    have hh := ht (root P w)
    rw [ring_sum P hf w] at hh
    exact hh
  have hshift : (∑ n ∈ S, G (step P (W n))) = ∑ n ∈ S, G (W n) := sum_step P hf w G
  have hcard : S.card = 9 := by rw [Finset.card_range,hn]
  have hl := Finset.sum_le_sum hlow
  have hu' := Finset.sum_le_sum hupp
  rw [Finset.sum_add_distrib,hshift,Finset.sum_const,hcard,nsmul_eq_mul] at hl
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,hcard,nsmul_eq_mul] at hu'
  norm_num at hl hu'
  linarith only [hl,hu',hsum,pi_lt_d6]

def BoxSolution : Prop :=
  ∃ L : Edge P → ℝ, ∀ e, 0 < L e ∧ Real.cosh (L e) ≤ 2 ∧
    (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) ≤ 2*π ∧
    (Real.cosh (L e) < 2 → (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2*π)

theorem nine_of_bounds (h₁ : SectorBound) (h₂ : SpokeBound) (hbox : BoxSolution P)
    (hf : NoFlip P) (hd : ∀ e, 9 ≤ degree P e) {L : Edge P → ℝ} (g : Geometry P L) :
    ∀ e, Real.cosh (L e) < 2 := by
  obtain ⟨K,hK⟩ := hbox
  have hlt := no_saturation P (Real.cosh ∘ K) h₁ h₂ (fun e => Local.cosh_gt (hK e).1)
    (fun e => (hK e).2.1) hf hd (fun e => (hK e).2.2.1)
  have he : Equations P K := ⟨fun i => (hK i).1,fun i => (hK i).2.2.2 (hlt i)⟩
  have heq := rigidity P g he
  rw [← heq]
  exact hlt

theorem nine_of_spoke (h₂ : SpokeBound)
    (hf : NoFlip P) (hd : ∀ e, 9 ≤ degree P e) {L : Edge P → ℝ} (g : Geometry P L) :
    ∀ e, Real.cosh (L e) < 2 :=
  nine_of_bounds P CFMPA.Sharp.nine_cost h₂ (CFMPA.Global.box_solution P) hf hd g

/-- R2 lines 2694–2781. Strictness holds without orientability. -/
theorem nine (hn : Review.NoReturn P) (hd : ∀ e, 9 ≤ degree P e)
    {L : Edge P → ℝ} (g : Geometry P L) : ∀ e, Real.cosh (L e) < 2 :=
  nine_of_spoke P Review.Nine.spoke
    (noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp hn)) hd g

/-- The length criterion for the supporting vector follows with a = 2.
Use the actual minimum rather than 1 to obtain strictness. -/
theorem supporting_of_nine (hn : Review.NoReturn P) (hd : ∀ e, 9 ≤ degree P e)
    {L : Edge P → ℝ} (g : Geometry P L) (t : T) :
    let A := gramOf (edgeMap P) (Real.cosh ∘ L) (fun e => Local.cosh_gt (g.1 e)) t
    ∃ p : Vec, (∀ i, 0 < p i) ∧ (∀ i, row A p i = -1) := by
  classical
  letI : Fintype (Edge P) := Fintype.ofSurjective _ (onto P)
  have he : (Finset.univ : Finset (Edge P)).Nonempty :=
    ⟨read P (t,0),Finset.mem_univ _⟩
  obtain ⟨e,_,hmin⟩ := Finset.exists_min_image _ (Real.cosh ∘ L) he
  have hh := nine P hn hd g
  have hp (e) : 1 < Real.cosh (L e) := Local.cosh_gt (g.1 e)
  apply Tilt.supporting _ (hp e).le (hh e).le (by linarith [hp e])
  · intro i j hij
    change -2 ≤ if i = j then 1 else -(Real.cosh ∘ L) _
    rw [if_neg hij]
    exact neg_le_neg (hh _).le
  · intro i j hij
    change (if i = j then 1 else -(Real.cosh ∘ L) _) ≤ _
    rw [if_neg hij]
    exact neg_le_neg (hmin _ (Finset.mem_univ _))

end CFMPA.Nine
