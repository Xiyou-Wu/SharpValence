import Lean_Code.Proofs.Family.Regular
import Lean_Code.Proofs.Family.Match
import Lean_Code.Proofs.Differences

/-! R2 §11, the family volume window and complexity bound. -/
noncomputable section
namespace CFMPA.Family
open CFMPA.Global CFMPA.Volume CFMPA.Local CFMP7 CFMP7.Spec Real
variable {n : ℕ} [NeZero n] (w : Word n)

theorem face_connected : FaceConnected (pairing w) := by
  intro t u
  let R := fun a b => ∃ i, (pairing w).mate a i = b
  let f := fun a => Relation.ReflTransGen R t a
  have K : ∀ a i, f a = f ((pairing w).mate a i) := by
    intro a i
    apply propext
    exact ⟨fun h => h.tail ⟨i,rfl⟩,
      fun h => h.tail ⟨(pairing w).label a i i,(pairing w).reverse a i⟩⟩
  have H := dual_connected w f K t u
  exact Eq.mp H (show f t from Relation.ReflTransGen.refl)

theorem gap_ineq {a b d e V v : ℝ} (hd : 0 < d) (he : 0 < e)
    (ha : v-a < 9*(2*π/d)^2/4) (hb : v-b < 9*(2*π/e)^2/4)
    (h : (d*a+e*b)/6 ≤ V) :
    (d+e)/6*v - V < 3*π^2/2*(1/d + 1/e) := by
  have H := add_lt_add (mul_lt_mul_of_pos_left ha hd) (mul_lt_mul_of_pos_left hb he)
  rw [show d*(9*(2*π/d)^2/4) + e*(9*(2*π/e)^2/4) = 9*π^2*(1/d+1/e) by
    field_simp; ring] at H
  linarith

variable [Fintype (Edge (pairing w))]

theorem family_gap (hn : 2 ≤ n) (v : ℝ) {L : Edge (pairing w) → ℝ}
    (h : Equations (pairing w) L) :
    3*(n:ℝ)*v - energy (pairing w) (cov (2*v)) L / 2 < 27*π^2/(65*n) := by
  let P := pairing w
  have H := (qua_energy P v (face_connected w) (seven w hn) h.1 h.2).1
  have H' := (div_nonneg (Finset.sum_nonneg fun t _ => D_nonneg (square P t))
    (by norm_num : (0:ℝ) ≤ 300)).trans H
  have H₀ := sub_nonneg.mp H'
  rw [avgReg,← Equiv.sum_comp (twoEdges w).symm,Fintype.sum_bool] at H₀
  let b := regular (F v) (ell P (ofBool w false))
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos _
  have K : ∀ j, ell P (ofBool w j) ≤ π/5 := by
    intro j
    rw [ell,div_le_div_iff₀ (deg_pos _ _) (by norm_num)]
    have hk : 10 ≤ degree P (ofBool w j) := by
      rw [degree_eq]
      cases j <;> simp <;> omega
    linarith only [mul_le_mul_of_nonneg_left (show (10:ℝ) ≤ degree P (ofBool w j) by exact_mod_cast hk) pi_pos.le]
  have Z := gap_ineq (deg_pos P (ofBool w true)) (deg_pos P (ofBool w false))
    (Reg.loss v (ell_pos _ _) (K true)) (Reg.loss v (ell_pos _ _) (K false)) H₀
  unfold P at Z
  rw [degree_eq,degree_eq] at Z
  norm_num at Z
  convert Z using 1
  · ring
  · field_simp
    <;> ring

theorem upper (hn : 2 ≤ n) (v : ℝ) {L : Edge (pairing w) → ℝ}
    (h : Equations (pairing w) L) :
    energy (pairing w) (cov (2*v)) L / 2 < 3*(n:ℝ)*v := by
  obtain ⟨hu,he⟩ := upper_regular (pairing w) v (seven w hn) h
  have H := mean_bounds (pairing w) (seven w hn)
  have he' : energy (pairing w) (cov (2*v)) L / 2 ≠
      (Fintype.card (Tet n):ℝ)*regular (F v) (meanAngle (pairing w)) := by
    intro eq
    have hh := he eq (ofBool w true) (ofBool w false)
    rw [degree_eq,degree_eq] at hh
    have hp := NeZero.pos n
    simp at hh
    omega
  have hk := (hu.lt_of_ne he').trans_le
    (mul_le_mul_of_nonneg_left (Reg.ceiling v H.1 H.2) (Nat.cast_nonneg _))
  simpa only [tet_card,Nat.cast_mul,Nat.cast_ofNat] using hk

end CFMPA.Family
