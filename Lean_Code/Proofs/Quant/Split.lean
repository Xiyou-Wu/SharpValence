import Lean_Code.Foundations.Annulus.Series

/-! R2 §5. Exact data in units of 10⁻⁴ for weights and first-step masses,
    10⁻² for the later shares and 10⁻⁸ for the child coefficients. -/
namespace CFMPA.Quant

inductive Kind where
  | I | J | K | M | N
  deriving DecidableEq, Repr
open Kind

def D : Kind → ℕ
  | I => 8916 | J => 11813 | K => 12055 | M => 11220 | N => 8658

def C : Kind → ℕ
  | I => 682 | J => 1130 | K => 853 | M => 923 | N => 597

def shares : Kind → List ℕ
  | I => [16,34,34,16]
  | J => [27,46,27]
  | K => [37,43,20]
  | M => [39,39,22]
  | N => [26,30,30,14]

theorem share_law (k : Kind) :
    (shares k).sum = 100 ∧ (shares k).all (· ≤ 46) ∧
    16 + (shares k).getLast! ≤ 43 := by
  cases k <;> decide

def U := 10000 + D J + D K
def P := 10000 + 2 * D I
def R := 10000 + 2 * D K
def V := 10000 + D M + D N
def W := C J + C K

/-- Diagonal child energy coefficient, including the center square. -/
def A (k : Kind) : ℕ :=
  match k, shares k with
  | I, [p,q,_,_] => 2*U*p^2 + 2*P*q^2 + 4*W*p*q + 4*C I*q^2
  | J, [r,s,_] => 2*U*r^2 + P*s^2 + 4*W*r*s
  | K, [t,u,v] => R*t^2 + P*u^2 + U*v^2 + 4*C K*t*u + 2*W*u*v
  | M, [w,z,k'] => V*w^2 + P*z^2 + U*k'^2 + 2*(C M+C N)*w*z + 2*W*z*k'
  | N, [l,m,n,j] => R*l^2 + P*(m^2+n^2) + U*j^2 + 4*C K*l*m + 4*C I*m*n + 2*W*n*j
  | _, _ => 0

/-- Off-diagonal coefficient read inwards from the common apex. -/
def B (k : Kind) : ℕ :=
  let α := (shares k).getLast!
  let β := ((shares k).dropLast).getLast!
  (10000+D J)*16*α + C J*(16*β+34*α)

def diagMargin : Kind → ℕ
  | I => 3424 | J => 6400 | K => 5590 | M => 4310 | N => 3632
def offMargin : Kind → ℕ
  | I => 6432 | J => 7764 | K => 4000 | M => 1464 | N => 3608

theorem margins (k : Kind) :
    A k + diagMargin k = 10000 * D k ∧ B k + offMargin k = 10000 * C k := by
  cases k <;> decide

abbrev Entry := Kind × ℕ × ℕ
def cross (u v : Entry) : ℕ :=
  C (if u.1 = I then v.1 else u.1) * (u.2.1 * v.2.2 + v.2.1 * u.2.2)

def energy : List Entry → ℕ
  | [] => 0
  | u :: us => D u.1 * u.2.1 * u.2.2 +
      (match us with | [] => 0 | v :: _ => cross u v) + energy us

def selfE (xs : List Entry) := energy (xs.map fun u => (u.1,u.2.1,u.2.1))
def normSq (xs : List Entry) := (xs.map fun u => u.2.1 ^ 2).sum

def angular : List Entry :=
  [(K,1830,0),(I,2110,0),(I,2120,0),(I,2110,0),(K,1830,0)]
def radialHalf : List Entry :=
  [(N,250,0),(I,250,0),(J,470,0),(I,525,0),(I,525,0),
   (J,590,0),(I,600,0),(I,600,0),(J,590,0),(I,600,0)]
def center := radialHalf ++ radialHalf.reverse
def leaves : List (List Entry) :=
  [[(M,250,0),(I,250,0),(K,0,0)],
   [(K,470,0),(I,525,0),(I,525,0),(K,280,280)],
   [(K,310,280),(I,600,0),(I,600,0),(K,290,280)],
   [(K,300,280),(I,600,0),(I,600,0),(K,300,280)],
   [(K,290,280),(I,600,0),(I,600,0),(K,310,280)],
   [(K,280,280),(I,525,0),(I,525,0),(K,470,0)],
   [(K,0,0),(I,250,0),(M,250,0)]]

set_option maxRecDepth 8192 in
theorem first_split :
    normSq angular = 20096400 ∧ selfE angular = 225581541800 ∧
    normSq center = 5346700 ∧ selfE center = 63173599600 ∧
    (leaves.map selfE).sum = 50977825000 ∧
    4 * (energy center + (leaves.map energy).sum) = 36306200000 ∧
    (leaves.map fun xs => (xs.map fun u => u.2.1).sum) =
      [500,1800,1800,1800,1800,1800,500] ∧
    ((center :: leaves).flatten.all fun u => u.2.2 ≤ u.2.1 && u.2.1 ≤ 600) ∧
    (angular.all fun u => u.2.1 ≤ 2120) := by
  decide +kernel

noncomputable section

def Astar : ℝ := 0.6521270836
def Rstar : ℝ := 0.1676184246
def Mstar : ℝ := 0.0363062

theorem budgets :
    (normSq angular : ℝ) / 10^8 + 2 * selfE angular / 10^12 = Astar ∧
    (normSq center : ℝ) / 10^8 + (selfE center + ((leaves.map selfE).sum : ℝ)) / 10^12 = Rstar ∧
    ((4 * (energy center + (leaves.map energy).sum) : ℕ) : ℝ) / 10^12 = Mstar := by
  obtain ⟨ha,hb,hc,hd,he,hf,_⟩ := first_split
  rw [ha,hb,hc,hd,he,hf]
  norm_num [Astar,Rstar,Mstar]

/-- Linear or cyclic chains, represented by positions and ordered neighboring pairs.
    The two sides are scaled by 10⁸, and the child side is in expanded form. -/
theorem bilinear_expanded {ι β : Type*} (s : Finset ι) (e : Finset β)
    (k : ι → Kind) (z : β → Kind) (l r : β → ι)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∑ i ∈ s, (A (k i) : ℝ) * (x i * y i)) +
    (∑ j ∈ e, (B (z j) : ℝ) * (x (l j) * y (r j) + x (r j) * y (l j))) ≤
    (∑ i ∈ s, 10000 * (D (k i) : ℝ) * (x i * y i)) +
    (∑ j ∈ e, 10000 * (C (z j) : ℝ) * (x (l j) * y (r j) + x (r j) * y (l j))) := by
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hx _) (hy _))
    exact_mod_cast (Nat.le.intro (margins (k i)).1)
  · apply Finset.sum_le_sum
    intro j _
    refine mul_le_mul_of_nonneg_right ?_
      (add_nonneg (mul_nonneg (hx _) (hy _)) (mul_nonneg (hx _) (hy _)))
    exact_mod_cast (Nat.le.intro (margins (z j)).2)

end
end CFMPA.Quant
