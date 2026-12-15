import Lean_Code.Proofs.Family.Counts
import Lean_Code.Proofs.Local.Rigidity

/-! R2 Theorem 1.5. Exact multiplicities in the family, using
homeomorphisms of actual spaces as the equivalence relation. -/
noncomputable section
namespace CFMPA.Family
open CFMPA.Kojima CFMP7 CFMP7.Spec
open scoped Classical ArithmeticFunction.Moebius

def homeSetoid (v : ℝ) : Setoid (Fiber v) where
  r a b := Nonempty (a.val.M.Space ≃ₜ b.val.M.Space)
  iseqv := ⟨fun _ => ⟨Homeomorph.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev HomeoTypes (v : ℝ) := Quotient (homeSetoid v)

def b (v : ℝ) := Nat.card (HomeoTypes v)

def HasOrder {v : ℝ} (z : HomeoTypes v) (r : ℕ) :=
  ∃ a : Fiber v, Quotient.mk (homeSetoid v) a = z ∧ a.val.order = r

def bOrder (v : ℝ) (r : ℕ) := Nat.card {c : HomeoTypes v // HasOrder c r}

theorem home_iff_iso {v : ℝ} (x y : Fiber v) :
    homeSetoid v x y ↔ isoSetoid v x y := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  have E := (V_eq_iff a.two (weight_le a.word) b.two (weight_le b.word)).mp
    (((family_volume a.word a.M.geo).symm.trans ha).trans
      (hb.symm.trans (family_volume b.word b.M.geo)))
  obtain ⟨m,hm,w,M⟩ := a
  obtain ⟨n,hn,u,N⟩ := b
  have eq : m = n := E.1
  subst n
  letI : NeZero m := ⟨by omega⟩
  exact (M.homeomorphic_iff N hm).trans (M.isometry_iff N hm).symm

def fiberEquiv (v : ℝ) : HomeoTypes v ≃ IsometryTypes v :=
  Quotient.congr (Equiv.refl _) home_iff_iso

theorem order_iff {v : ℝ} (z : HomeoTypes v) (r : ℕ) :
    HasOrder z r ↔ isomOrder (fiberEquiv v z) = r := by
  constructor
  · rintro ⟨a,rfl,h⟩; exact h
  · induction z using Quotient.inductionOn with
    | _ a => exact fun h => ⟨a,rfl,h⟩

theorem b_eq (v : ℝ) : b v = number v := Nat.card_congr (fiberEquiv v)

theorem bOrder_eq (v : ℝ) (r : ℕ) : bOrder v r = refined v r :=
  Nat.card_congr (Equiv.subtypeEquiv (fiberEquiv v) (fun z => order_iff z r))

variable {n : ℕ} [NeZero n] {j r : ℕ} (hn : 2 ≤ n) (hj : j ≤ n)
include hn hj
theorem b_formula :
    (b (V n j) : ℝ) = 1/(n:ℝ) *
      ∑ d ∈ (n.gcd j).divisors, (d.totient : ℝ) * (n/d).choose (j/d) := by
  rw [b_eq,fiber_multiplicity hn hj]

theorem b_lower : ⌈1/(n:ℝ) * n.choose j⌉₊ ≤ b (V n j) := by
  rw [b_eq]; exact fiber_lower hn hj

omit hj in
theorem b_central : (2:ℝ)^n / (n*(n+1:ℝ)) ≤ b (V n (n/2)) := by
  rw [b_eq]; exact fiber_central hn

theorem b_order_formula (hr : r ∣ n.gcd j) :
    (bOrder (V n j) r : ℝ) = (r:ℝ)/n *
      ∑ d ∈ (n.gcd j/r).divisors, (μ d : ℤ) * ((n/(r*d)).choose (j/(r*d)):ℝ) := by
  rw [bOrder_eq,fiber_refined hn hj hr]

omit hj in
theorem b_odd (h : n = 2*j+1) :
    (b (V n j) : ℝ) = (n.choose j : ℝ) / n ∧
      ∀ a : Fiber (V n j), ∀ g : a.val.M.Space ≃ᵢ a.val.M.Space, g = 1 := by
  obtain ⟨_,H⟩ := fiber_odd hn h
  refine ⟨?_,fun a g => ?_⟩
  · have hc : n.gcd j = 1 := by
      have i := Nat.gcd_dvd_left n j
      have k := Nat.gcd_dvd_right n j
      rw [h] at i k ⊢
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right k 2)).mp i)
    rw [b_formula hn (show j ≤ n by omega),hc]
    simp [div_eq_mul_inv,mul_comm]
  · have e : Nat.card (a.val.M.Space ≃ᵢ a.val.M.Space) = 1 := H (Quotient.mk _ a)
    exact (Nat.card_eq_one_iff_unique.mp e).1.elim _ _

omit hn hj in
theorem b_six (M : WordSpace AABABB) (N : WordSpace AABBAB) :
    physical (pairing AABABB) M.L = V 6 3 ∧ physical (pairing AABBAB) N.L = V 6 3 ∧
      ¬ Nonempty (M.Space ≃ₜ N.Space) :=
  ⟨(fiber_six M N).1,(fiber_six M N).2.1,fun h => (fiber_six M N).2.2
    ((M.isometry_iff N (by decide)).mpr ((M.homeomorphic_iff N (by decide)).mp h))⟩

end CFMPA.Family
#print axioms CFMPA.Family.b_formula
#print axioms CFMPA.Family.b_order_formula
#print axioms CFMPA.Family.b_odd
