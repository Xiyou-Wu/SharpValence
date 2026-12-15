import Lean_Code.Proofs.Local.Sector

/-! R2 Lemma nine. Summation over the two distinct intervals adjacent to a
spoke and a proof that every saturated occurrence is one of nine sectors. -/
noncomputable section
namespace CFMPA.Nine
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Cover CFMPA.Cover.Ring
open Equiv Real Set

private theorem two_terms {α : Type} {S : Finset α} {f : α → ℝ} {a b : α} {c : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (h : ∀ i ∈ S, c ≤ f i) :
    (S.card : ℝ)*c + (f a-c) + (f b-c) ≤ ∑ i ∈ S, f i := by
  classical
  have hh : ∀ i ∈ S, c + (if i = a then f a-c else 0) +
      (if i = b then f b-c else 0) ≤ f i := by
    intro i hi
    by_cases hia : i = a
    · subst i; simp [hne]
    by_cases hib : i = b
    · subst i; simp [hne.symm]
    simpa [hia,hib] using h i hi
  simpa [Finset.sum_add_distrib,ha,hb] using Finset.sum_le_sum hh

variable {T : Type} [Fintype T] (P : Pairing T) (X : Edge P → ℝ)

def Subsolution : Prop := ∀ e, (∑ s ∈ slots P e, dihedral P X s) ≤ 2*π

theorem central (h : SpokeBound) (hp : ∀ e, 1 < X e) (hu : ∀ e, X e ≤ 2)
    (hd : ∀ e, 9 ≤ degree P e) (ht : Subsolution P X)
    (e : Edge P) (he : X e = 2) :
    degree P e = 9 ∧ ∀ s ∈ slots P e, dihedral P X s ≤ 85/100 := by
  have hb (s) (hs : s ∈ slots P e) : 6796/10000 ≤ dihedral P X s := by
    have hh := lower P X h hp hu e (by rw [he]; norm_num) s hs
    simpa [he] using hh
  have hsum : (degree P e : ℝ) * (6796/10000) ≤ 2 * π := by
    apply le_trans _ (ht e)
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hb
  have hn : degree P e = 9 := by
    have hh : (degree P e : ℝ) < 10 := by linarith only [hsum, pi_lt_d6]
    have hn' : degree P e < 10 := by exact_mod_cast hh
    exact le_antisymm (Nat.le_of_lt_succ hn') (hd _)
  refine ⟨hn, fun s hs => ?_⟩
  have hle := Finset.single_le_sum (f := fun u => dihedral P X u - 6796/10000)
    (fun u hu => sub_nonneg.mpr (hb _ hu)) hs
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,show (slots P e).card = 9 from hn] at hle
  norm_num at hle
  linarith only [hle,ht e,pi_lt_d6]

omit [Fintype T] in
theorem enhanced (h : SpokeBound) (hp : ∀ e, 1 < X e) (hu : ∀ e, X e ≤ 2)
    (w : Frame T) (hw : X (root P w) = 2) (ha : 188/100 ≤ x P X w 0 3) :
    955/1000 + 12/10*(2-x P X w 0 3) - cost P X w ≤ dihedral P X (pos (spoke w)) := by
  have hb (i j) : x P X w i j ∈ Icc 1 2 := ⟨(hp _).le,hu _⟩
  have he := (h _ _ _ _ _ _ ⟨ha,(hb 0 3).2⟩ (hb 0 1) (hb 0 2) (hb 1 3) (hb 2 3) (hb 1 2)).2 hw
  rw [angle_spoke P X hp]
  unfold cost
  linarith only [he]

theorem pair_cost (h : SpokeBound) (hp : ∀ e, 1 < X e) (hu : ∀ e, X e ≤ 2)
    (hf : NoFlip P) (hd : ∀ e, 9 ≤ degree P e) (ht : Subsolution P X)
    (w : Frame T) (hw : X (root P w) = 2) :
    38/100 ≤ cost P X w + cost P X (walkFace P w) := by
  classical
  let v := walkFace P w
  let e := root P (spoke w)
  have he : x P X w 0 3 = X e := rfl
  have he' : root P (spoke v) = e := by
    unfold v
    rw [← walk_spoke,root_walk]
  have hev : x P X v 0 3 = X e := congrArg X he'
  have hv : X (root P v) = 2 := by rw [show v = walkFace P w from rfl,root_walk,hw]
  by_contra! hsmall
  have hs : cost P X w + cost P X v < 38/100 := hsmall
  have hb (u : Frame T) : 18/10 * (2-x P X u 0 3) ≤ cost P X u := by
    unfold cost
    have hu' : x P X u 1 2 ≤ 2 := hu _
    have hp' : 1 < x P X u 2 3 := hp _
    linarith only [hu',hp']
  have ha : 188/100 ≤ X e := by linarith only [hb w,hb v,he,hev,hs]
  let c := 6796/10000 - 34/100*(2-X e)
  have hc : 0 ≤ c := by unfold c; linarith only [ha]
  have h₁ := enhanced P X h hp hu w hw (by rwa [he])
  have h₂ := enhanced P X h hp hu v hv (by rwa [hev])
  have hm : pos (spoke w) ∈ slots P e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hm' : pos (spoke v) ∈ slots P e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩
  have hne : pos (spoke w) ≠ pos (spoke v) := by
    unfold v
    rw [← walk_spoke]
    exact pos_walkFace_ne P hf hd _
  have hsum := (two_terms (c := c) hm hm' hne (lower P X h hp hu e ha)).trans (ht e)
  have hcard : (9:ℝ) ≤ (slots P e).card := by exact_mod_cast hd e
  have hle := mul_le_mul_of_nonneg_right hcard hc
  unfold c at hle hsum
  linarith only [hu e,h₁,h₂,he,hev,hs,hle,hsum,pi_lt_d6]

end CFMPA.Nine
