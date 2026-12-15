import Lean_Code.Foundations.Descent.BlockControl

/-! Uniform Lipschitz control in barycentric coordinates. -/
namespace CFMP7.Descent.Rigidity
open CFMP7.Realization CFMP7.Kernel
noncomputable section

abbrev Scalar := Realization.Gram → Realization.Gram → Vec → ℝ

def UniformScalar (c : ℝ) (f : Scalar) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ A B, BoundedShape A c → BoundedShape B c →
    ∀ x y, Block A x → Block A y →
      |f A B x| ≤ M ∧ |f A B x - f A B y| ≤ M * dist x y

namespace UniformScalar
variable {c : ℝ} {f g : Scalar}

theorem const (a : ℝ) : UniformScalar c (fun _ _ _ => a) := by
  refine ⟨|a|+1,by positivity,?_⟩
  intro _ _ _ _ _ _ _ _
  exact ⟨by linarith,by rw [sub_self,abs_zero]; positivity⟩

theorem coord (i : Idx) : UniformScalar c (fun _ _ x => x i) := by
  refine ⟨1,one_pos,?_⟩
  intro A B _ _ x y hx hy
  constructor
  · rw [abs_of_nonneg (hx.nonneg i),← hx.total]
    exact Finset.single_le_sum (f := x) (fun _ _ => hx.nonneg _) (Finset.mem_univ _)
  · rw [one_mul,← Real.dist_eq]
    exact dist_le_pi_dist x y i

theorem neg (hf : UniformScalar c f) : UniformScalar c (fun A B x => -f A B x) := by
  obtain ⟨M,p,h⟩ := hf
  refine ⟨M,p,?_⟩
  intro A B a b x y hx hy
  rw [abs_neg,neg_sub_neg,abs_sub_comm]
  exact h A B a b x y hx hy

theorem add (hf : UniformScalar c f) (hg : UniformScalar c g) :
    UniformScalar c (fun A B x => f A B x + g A B x) := by
  obtain ⟨M,p,h⟩ := hf
  obtain ⟨N,q,k⟩ := hg
  refine ⟨M+N,add_pos p q,?_⟩
  intro A B a b x y hx hy
  obtain ⟨h1,h2⟩ := h A B a b x y hx hy
  obtain ⟨k1,k2⟩ := k A B a b x y hx hy
  refine ⟨(abs_add_le _ _).trans (add_le_add h1 k1),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h2 k2)

theorem sub (hf : UniformScalar c f) (hg : UniformScalar c g) :
    UniformScalar c (fun A B x => f A B x - g A B x) := hf.add hg.neg

theorem mul (hf : UniformScalar c f) (hg : UniformScalar c g) :
    UniformScalar c (fun A B x => f A B x * g A B x) := by
  obtain ⟨M,p,h⟩ := hf
  obtain ⟨N,q,k⟩ := hg
  refine ⟨2*M*N,by positivity,?_⟩
  intro A B a b x y hx hy
  obtain ⟨h1,h2⟩ := h A B a b x y hx hy
  obtain ⟨k1,k2⟩ := k A B a b x y hx hy
  have k3 := (k A B a b y x hy hx).1
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h1 k1 (abs_nonneg _) p.le).trans (by nlinarith)
  · rw [show f A B x * g A B x - f A B y * g A B y =
        f A B x * (g A B x-g A B y) + (f A B x-f A B y)*g A B y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul h1 k2 (abs_nonneg _) p.le)
      (mul_le_mul h2 k3 (abs_nonneg _) (by positivity))).trans
    exact le_of_eq (by ring)

theorem max_zero (hf : UniformScalar c f) :
    UniformScalar c (fun A B x => max (f A B x) 0) := by
  obtain ⟨M,p,h⟩ := hf
  refine ⟨M,p,?_⟩
  intro A B a b x y hx hy
  obtain ⟨h1,h2⟩ := h A B a b x y hx hy
  refine ⟨?_,?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans h1) p.le
  · have hh := abs_le.mp h2
    rw [abs_le]
    rcases le_total (f A B x) 0 with hx'|hx' <;>
      rcases le_total (f A B y) 0 with hy'|hy' <;>
      simp only [max_eq_left,max_eq_right,hx',hy'] <;> constructor <;> linarith

theorem inv (hf : UniformScalar c f) {δ : ℝ} (hd : 0 < δ)
    (low : ∀ A B, BoundedShape A c → BoundedShape B c → ∀ x, Block A x → δ ≤ f A B x) :
    UniformScalar c (fun A B x => (f A B x)⁻¹) := by
  obtain ⟨M,p,h⟩ := hf
  refine ⟨δ⁻¹ + M / (δ*δ),by positivity,?_⟩
  intro A B a b x y hx hy
  have h1 := low A B a b x hx
  have h2 := low A B a b y hy
  have px := hd.trans_le h1
  have py := hd.trans_le h2
  constructor
  · rw [abs_of_pos (inv_pos.mpr px)]
    exact (inv_anti₀ hd h1).trans (le_add_of_nonneg_right (by positivity))
  · rw [show (f A B x)⁻¹ - (f A B y)⁻¹ =
        (f A B y-f A B x)/(f A B x*f A B y) by field_simp,
        abs_div,abs_of_pos (mul_pos px py),abs_sub_comm]
    have h3 := (h A B a b x y hx hy).2
    calc
      _ ≤ M * dist x y / (δ * δ) := (div_le_div_of_nonneg_right h3 (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul h1 h2 hd.le px.le))
      _ ≤ _ := by rw [add_mul,div_mul_eq_mul_div];exact le_add_of_nonneg_left (by positivity)

end UniformScalar
end
end CFMP7.Descent.Rigidity
