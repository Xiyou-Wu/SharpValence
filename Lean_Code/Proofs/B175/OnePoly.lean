import Lean_Code.Proofs.B175.Tables
import Lean_Code.Proofs.B175.OneCheck
import Lean_Code.Proofs.B175.Center

/-! Exact outward enclosure for the Gram polynomial. Tests contain
only natural-number arithmetic. Positive and negative monomials use
opposite ends of each interval. -/
noncomputable section
namespace CFMPA.B175
open CFMPA.Sharp

def posTerms {R : Type} [CommSemiring R] (q : R) (x : Fin 6 → R) : R :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  q^2 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2) +
    2*q*(a*b*d + a*c*e + b*c*f + d*e*f) +
    2*(a*c*d*f + a*b*e*f + b*c*d*e)

def negTerms {R : Type} [CommSemiring R] (q : R) (x : Fin 6 → R) : R :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  2*q^4 + (a^2*f^2 + b^2*e^2 + c^2*d^2)

def lower (t : Base) (i : Fin 6) := X (proj t i) - 10^34
def upper (t : Base) (i : Fin 6) := X (proj t i) + 10^34

def boxValid (n : ℕ) : Bool :=
  let t : Base := ⟨n % 175,Nat.mod_lt _ (by decide)⟩
  n == 174 || decide (negTerms (10^40) (upper t) ≤ posTerms (10^40) (lower t))

theorem gram_scale (q : ℝ) (x : Fin 6 → ℝ) :
    posTerms q (fun i => q*x i) - negTerms q (fun i => q*x i) =
      q^4 * (CFMP7.Gram.delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 1) := by
  unfold posTerms negTerms CFMP7.Gram.delta
  ring

theorem monotone_pos {x y : Fin 6 → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) : posTerms q x ≤ posTerms q y := by
  have hy (i) := (hx i).trans (h i)
  have hx0 := hx 0
  have hy0 := hy 0
  have hx1 := hx 1
  have hy1 := hy 1
  have hx2 := hx 2
  have hy2 := hy 2
  have hx3 := hx 3
  have hy3 := hy 3
  have hx4 := hx 4
  have hy4 := hy 4
  have hx5 := hx 5
  have hy5 := hy 5
  dsimp only [posTerms]
  gcongr <;> first | apply hx | apply hy | apply h

theorem monotone_neg {x y : Fin 6 → ℝ} {q : ℝ}
    (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) : negTerms q x ≤ negTerms q y := by
  have hy (i) := (hx i).trans (h i)
  dsimp only [negTerms]
  gcongr <;> first | apply hx | apply hy | apply h

theorem castTerms (u l : Fin 6 → ℕ) (q : ℕ) (h : negTerms q u ≤ posTerms q l) :
    negTerms (q:ℝ) (fun i => (u i:ℝ)) ≤ posTerms (q:ℝ) (fun i => (l i:ℝ)) := by
  dsimp only [negTerms,posTerms] at h ⊢
  exact_mod_cast h

theorem box_sound (t : Base) (ht : t ≠ 174) (htest : boxValid t.val = true)
    (x : Fin 6 → ℝ) (hx : ∀ i, 1 ≤ x i)
    (h : ∀ i, |x i - ((X (proj t i):ℝ)/10^40)| ≤ 1/10^6) :
    1 ≤ CFMP7.Gram.delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have ne : t.val ≠ 174 := fun he => ht (Fin.ext he)
  have he : (⟨t.val % 175,Nat.mod_lt _ (by decide)⟩ : Base) = t :=
    Fin.ext (Nat.mod_eq_of_lt t.isLt)
  simp only [boxValid,Bool.or_eq_true,beq_iff_eq,ne,false_or,decide_eq_true_eq,he] at htest
  have test : negTerms (10^40:ℝ) (fun i => (upper t i:ℝ)) ≤
      posTerms (10^40:ℝ) (fun i => (lower t i:ℝ)) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using castTerms (upper t) (lower t) (10^40) htest
  have hlo (i) : (lower t i:ℝ) ≤ 10^40 * x i := by
    have hu : 10^34 ≤ X (proj t i) := (by decide : 10^34 ≤ 10^40).trans (X_pos _).le
    rw [lower,Nat.cast_sub hu,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [(abs_le.mp (h i)).1]
  have hhi (i) : 10^40 * x i ≤ (upper t i:ℝ) := by
    rw [upper,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [(abs_le.mp (h i)).2]
  have hn (i) : 0 ≤ (10:ℝ)^40 * x i := mul_nonneg (by positivity) (zero_le_one.trans (hx i))
  have hg := (monotone_neg hn hhi).trans (test.trans (monotone_pos (by positivity)
    (fun i => Nat.cast_nonneg _) hlo))
  have hpos := sub_nonneg.mpr hg
  rw [gram_scale] at hpos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos (by positivity))

end CFMPA.B175
