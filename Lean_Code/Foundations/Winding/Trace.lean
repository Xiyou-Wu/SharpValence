import Lean_Code.Foundations.Winding.Orientation

/-! R1 245–260. Attach a marked list of visited disks to its real lift.
Each time interval stays inside the open half-plane of the disk's own center.
A disk label may have multiple distinct intervals. -/
namespace CFMP7.Winding
open Real
open scoped unitInterval ComplexConjugate
noncomputable section

def rayOf (u : Spec.V4) : ℂ := ⟨u 1, u 2⟩
def offset (u : Spec.V4) (z : ℂ) : ℝ := (z / rayOf u).arg

theorem turn_arg {u v : Spec.V4} (hu : rayOf u ≠ 0) (hv : rayOf v ≠ 0) :
    Ball.turn u v = (conj (rayOf u) * rayOf v).arg := by
  let z := conj (rayOf u) * rayOf v
  have hn : z ≠ 0 := mul_ne_zero (by simpa) hv
  have hr : z.re = u 1 * v 1 + u 2 * v 2 := by simp [z, rayOf]
  have hi : z.im = u 1 * v 2 - u 2 * v 1 := by simp [z, rayOf]; ring
  have hnorm : ‖z‖ = √((u 1^2 + u 2^2)*(v 1^2 + v 2^2)) := by
    rw [Complex.norm_def]
    simp [z, Complex.normSq_apply, rayOf, sq]
    ring_nf
  change _ = z.arg
  unfold Ball.turn
  dsimp only
  rw [← hr, ← hi, ← hnorm]
  split
  · exact (Complex.arg_of_im_neg ‹_›).symm
  · exact (Complex.arg_of_im_nonneg_of_ne_zero (by order) hn).symm

theorem short_turn {u v : Spec.V4} {z : ℂ} (hz : z ≠ 0)
    (hu : 0 < (z / rayOf u).re) (hv : 0 < (z / rayOf v).re) :
    Ball.turn u v = offset u z - offset v z := by
  have hu' : rayOf u ≠ 0 := by intro h; simp [h] at hu
  have hv' : rayOf v ≠ 0 := by intro h; simp [h] at hv
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  rw [turn_arg hu' hv']
  unfold offset
  have hm : ((z / rayOf u).arg - (z / rayOf v).arg : ℝ) ∈ Set.Ioc (-π) π := by
    constructor <;> linarith
  have he : ((conj (rayOf u) * rayOf v).arg : Angle) =
      (((z / rayOf u).arg - (z / rayOf v).arg : ℝ) : Angle) := by
    rw [Angle.coe_sub, Complex.arg_div_coe_angle hz hu', Complex.arg_div_coe_angle hz hv',
      Complex.arg_mul_coe_angle (by simpa) hv', Complex.arg_conj_coe_angle]
    abel
  exact (Complex.arg_coe_angle_toReal_eq_arg _).symm.trans
    ((congrArg Angle.toReal he).trans (Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hm))

variable {V : Type} {n : V → Spec.V4} {γ : I → ℂ} {f : I → ℝ}

inductive Visits (n : V → Spec.V4) (γ : I → ℂ) : I → V → List V → ℝ → Prop
  | last (a : I) (x : V)
      (hx : ∀ s ∈ Set.Icc a 1, 0 < (γ s / rayOf (n x)).re) :
      Visits n γ a x [] (offset (n x) (γ 1))
  | next {a b : I} (x : V) {y : V} {ys : List V} {δ : ℝ}
      (hab : a ≤ b) (hx : ∀ s ∈ Set.Icc a b, 0 < (γ s / rayOf (n x)).re)
      (tail : Visits n γ b y ys δ) : Visits n γ a x (y :: ys) δ

theorem Visits.start {a : I} {x : V} {xs : List V} {δ : ℝ}
    (h : Visits n γ a x xs δ) : 0 < (γ a / rayOf (n x)).re := by
  cases h with
  | last _ _ hx => exact hx _ (Set.left_mem_Icc.mpr le_top)
  | next _ hab hx _ => exact hx _ (Set.left_mem_Icc.mpr hab)

theorem one_visit {a b : I} {u : Spec.V4} (hab : a ≤ b)
    (hu : ∀ s ∈ Set.Icc a b, 0 < (γ s / rayOf u).re)
    (hc : Continuous γ) (hn : ∀ s, γ s ≠ 0) (hf : Continuous f)
    (he : ∀ s, (f s : Angle) = ((γ s).arg : Angle)) :
    f b - f a = offset u (γ b) - offset u (γ a) := by
  let A := Set.Icc a b
  haveI : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let a' : A := ⟨a, Set.left_mem_Icc.mpr hab⟩
  let b' : A := ⟨b, Set.right_mem_Icc.mpr hab⟩
  have h0 : rayOf u ≠ 0 := by
    intro h
    have := hu a a'.2
    simp [h] at this
  have ho : Continuous (fun s : A => offset u (γ s)) :=
    Complex.continuousOn_arg.comp_continuous
      ((hc.comp continuous_subtype_val).div_const _) (fun s => Or.inl (hu s s.2))
  have ht : Continuous (fun s : A => f s - f a) :=
    (hf.comp continuous_subtype_val).sub continuous_const
  have hs : Continuous (fun s : A => offset u (γ s) - offset u (γ a)) := ho.sub continuous_const
  have hθ (s : A) : ((f s - f a : ℝ) : Angle) =
      ((offset u (γ s) - offset u (γ a) : ℝ) : Angle) := by
    unfold offset
    rw [Angle.coe_sub, Angle.coe_sub, he, he, Complex.arg_div_coe_angle (hn _) h0,
      Complex.arg_div_coe_angle (hn _) h0]
    abel
  exact congr_fun (lifted_swap ht hs hθ a' (by simp [a'])) b'

theorem Visits.trace {a : I} {x : V} {xs : List V} {δ : ℝ}
    (h : Visits n γ a x xs δ) (hc : Continuous γ) (hn : ∀ s, γ s ≠ 0)
    (hf : Continuous f) (he : ∀ s, (f s : Angle) = ((γ s).arg : Angle)) :
    Ball.traceAngle n (x :: xs) = f 1 - f a + offset (n x) (γ a) - δ := by
  induction h with
  | last a x hx =>
    have h := one_visit (b := 1) le_top hx hc hn hf he
    simp [Ball.traceAngle]
    linarith
  | @next a b x y ys δ hab hx tail ih =>
    have h := one_visit hab hx hc hn hf he
    have e := short_turn (hn b) (hx b (Set.right_mem_Icc.mpr hab)) tail.start
    have hstep : Ball.traceAngle n (x :: y :: ys) =
        Ball.turn (n x) (n y) + Ball.traceAngle n (y :: ys) := by simp [Ball.traceAngle]
    rw [hstep, e, ih]
    linarith

theorem tracks_trace {S : Shrink} {x : V} {xs : List V} {H : I × I → ℂ}
    (hH : Continuous H) (hn : ∀ p, H p ≠ 0) (h0 : ∀ s, H (0,s) = S.ray (0,s))
    (hs : ∀ t, H (t,0) = H (0,0)) (he : ∀ t, H (t,1) = H (0,1))
    (hv : Visits n (fun s => H (1,s)) 0 x xs (S.endOffset 0))
    (hk : S.startOffset 0 = offset (n x) (H (1,0))) :
    Tracks S (Ball.traceAngle n (x :: xs)) := by
  refine ⟨H, hH, hn, h0, hs, he, ?_⟩
  have hc : Continuous (fun s => H (1,s)) := hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨_, hf, hf'⟩ := path_lift hc (fun _ => hn _)
  rw [variation_eq_of_lift hf hf', hk]
  exact hv.trace hc (fun _ => hn _) hf hf'

end
end CFMP7.Winding
