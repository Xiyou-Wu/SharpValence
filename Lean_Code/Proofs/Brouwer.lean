import Lean_Code.Proofs.CubeFixed
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Brouwer fixed point in the three-dimensional Euclidean space.
First retract the ambient space onto the given convex compact set. -/
noncomputable section
namespace CFMPA.Brouwer
open Set
abbrev E := EuclideanSpace ℝ (Fin 3)

theorem project {K : Set E} (hc : Convex ℝ K) (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ p : E → E, Continuous p ∧ (∀ x, p x ∈ K) ∧ (∀ x ∈ K, p x = x) ∧
      (∀ x y, y ∈ K → inner ℝ (x - p x) (y - p x) ≤ 0) := by
  choose p hp h using exists_norm_eq_iInf_of_complete_convex hn hk.isComplete hc
  have H (x y : E) (hy : y ∈ K) : inner ℝ (x - p x) (y - p x) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hc (hp x)).mp (h x) y hy
  refine ⟨p,?_,hp,?_,H⟩
  · apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    have H₁ := H x (p y) (hp y)
    have H₂ := H y (p x) (hp x)
    rw [← neg_sub (p x) (p y),inner_neg_right] at H₁
    have H₃ : inner ℝ (x-y) (p x-p y) ≤ ‖x-y‖ * ‖p x-p y‖ :=
      (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) _ _)
    have eq : x-y = (x-p x) - (y-p y) + (p x-p y) := by abel
    conv_lhs at H₃ => rw [eq,inner_add_left,inner_sub_left,real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (x-y),norm_nonneg (p x-p y)]
  intro x hx
  have a := H x x hx
  rw [real_inner_self_eq_norm_sq] at a
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-p x)] : ‖x-p x‖ = 0))).symm

theorem fixed {K : Set E} (hc : Convex ℝ K) (hk : IsCompact K) (hn : K.Nonempty)
    {f : E → E} (hf : ContinuousOn f K) (hm : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨p,hp,hk',hi,_⟩ := project hc hk hn
  obtain ⟨B,hB⟩ := hk.isBounded.exists_norm_le
  let g : C → C := fun x => WithLp.ofLp (f (p (WithLp.toLp 2 x)))
  have ht : Continuous (fun x : C => p (WithLp.toLp 2 x)) :=
    hp.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  have hg : Continuous g := (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
    (hf.comp_continuous ht (fun x => hk' _))
  have hb (x : C) (i : Fin 3) : |g x i| < |B| + 1 := by
    refine lt_of_le_of_lt (PiLp.norm_apply_le (f (p (WithLp.toLp 2 x))) i) ?_
    exact lt_of_le_of_lt (hB _ (hm (hk' _))) (by linarith [le_abs_self B])
  obtain ⟨x,hx⟩ := fixed_box (by positivity) hg hb
  let a : E := WithLp.toLp 2 x
  have e : f (p a) = a := congrArg (WithLp.toLp 2) hx
  have ha : a ∈ K := e ▸ hm (hk' a)
  exact ⟨a,ha,by rwa [hi a ha] at e⟩
end CFMPA.Brouwer
