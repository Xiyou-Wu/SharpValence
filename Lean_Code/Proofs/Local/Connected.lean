import Lean_Code.Proofs.Local.Segment
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Preconnectedness in length space via a global section in cosh coordinates.
The section replaces the last coordinate f by 1 + N₀/(a²-1), so that
N = -(a²-1) and |N| is strictly smaller than both face factors. -/
noncomputable section
namespace CFMPA.Local
open CFMPA.Global CFMP7 Set Real

private def box : Set Six := {x | ∀ i, 1 < x i}
private def good : Set Six := {x | x ∈ box ∧ 0 < disc x}
private def secVal (a b c d e : ℝ) :=
  1 + (b*c+d*e+a*(b*e+c*d))/(a^2-1)

private def sec (x : Six) : Six :=
  fun i => if i = 5 then secVal (x 0) (x 1) (x 2) (x 3) (x 4) else x i

private theorem sec_good {x : Six} (hx : x ∈ box) : sec x ∈ good := by
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hd := hx 3
  have he := hx 4
  have hs : 0 < x 0 ^ 2 - 1 := by nlinarith
  constructor
  · intro i
    unfold sec
    split_ifs
    · unfold secVal
      exact lt_add_of_pos_right _ (by positivity)
    · exact hx i
  · change 0 < Gram.delta (x 0) (x 1) (x 2) (x 3) (x 4)
      (secVal (x 0) (x 1) (x 2) (x 3) (x 4))
    apply pos_of_mul_pos_right _ hs.le
    rw [← Gram.gram]
    have hn : Gram.num (x 0) (x 1) (x 2) (x 3) (x 4)
        (secVal (x 0) (x 1) (x 2) (x 3) (x 4)) = -(x 0^2-1) := by
      unfold Gram.num secVal
      field_simp
      ring
    rw [hn, neg_sq, sq (x 0 ^ 2 - 1)]
    apply sub_pos.mpr
    have hl (b d : ℝ) (hb : 1 < b) (hd : 1 < d) :
        x 0 ^ 2 - 1 < Gram.face (x 0) b d := by
      unfold Gram.face
      linarith only [show 0 < b ^ 2 + d ^ 2 + 2 * x 0 * b * d by positivity]
    exact mul_lt_mul (hl _ _ hb hd) (hl _ _ hc he).le hs
      (Gram.face_pos ha.le hb.le hd.le).le

private theorem sec_cont : ContinuousOn sec box := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i = 5
  · simp only [sec, if_pos hi, secVal]
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have ha := hx 0
    exact ne_of_gt (by nlinarith)
  · simp only [sec, if_neg hi]
    fun_prop

private theorem box_convex : Convex ℝ box := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ioi (𝕜 := ℝ) (1 : ℝ) (hx i) (hy i) ha hb hab

/-- Concavity of the determinant criterion in the last coordinate. -/
private theorem mix_last {a b c d e f g r s : ℝ} (ha : 1 < a) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hrs : r+s = 1) (hf : 0 < Gram.delta a b c d e f)
    (hg : 0 < Gram.delta a b c d e g) :
    0 < Gram.delta a b c d e (r*f+s*g) := by
  have h : 0 < r * Gram.delta a b c d e f + s * Gram.delta a b c d e g :=
    convex_Ioi (𝕜 := ℝ) (0 : ℝ) hf hg hr hs hrs
  apply h.trans_le
  have heq : Gram.delta a b c d e (r*f+s*g) =
      r * Gram.delta a b c d e f + s * Gram.delta a b c d e g +
      r*s*(a^2-1)*(f-g)^2 := by
    rw [show s = 1 - r by linarith]
    unfold Gram.delta
    ring
  rw [heq]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg hr hs)
    (show 0 ≤ a^2-1 by nlinarith)) (sq_nonneg _))

private def fiber (x : Six) := {y : Six | y ∈ good ∧ ∀ i, i ≠ 5 → y i = x i}

private theorem fiber_convex (x : Six) : Convex ℝ (fiber x) := by
  rintro y ⟨⟨hy, hdy⟩, ey⟩ z ⟨⟨hz, hdz⟩, ez⟩ a b ha hb hab
  have eq (i : Fin 6) (hi : i ≠ 5) : (a • y + b • z) i = x i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ey i hi, ez i hi,
      ← add_mul, hab, one_mul]
  refine ⟨⟨box_convex hy hz ha hb hab, ?_⟩,eq⟩
  have h0 := hy 0
  unfold disc at *
  rw [ey 0 (by decide), ey 1 (by decide), ey 2 (by decide),
      ey 3 (by decide), ey 4 (by decide)] at hdy
  rw [ey 0 (by decide)] at h0
  rw [ez 0 (by decide), ez 1 (by decide), ez 2 (by decide),
      ez 3 (by decide), ez 4 (by decide)] at hdz
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide),
      eq 3 (by decide), eq 4 (by decide)]
  exact mix_last h0 ha hb hab hdy hdz

private theorem good_preconnected : IsPreconnected good := by
  let z : Six := fun _ => 2
  have hz : z ∈ box := fun _ => by norm_num [z]
  apply isPreconnected_of_forall (sec z)
  intro x hx
  have hb : sec '' box ⊆ good := by rintro _ ⟨y,hy,rfl⟩; exact sec_good hy
  have hf : fiber x ⊆ good := fun _ h => h.1
  refine ⟨sec '' box ∪ fiber x, union_subset hb hf,
    Or.inl (mem_image_of_mem sec hz), Or.inr ⟨hx,fun _ _ => rfl⟩,?_⟩
  apply IsPreconnected.union (s := sec '' box) (t := fiber x) (sec x) (mem_image_of_mem sec hx.1)
    ⟨sec_good hx.1,fun i hi => by simp [sec, hi]⟩
  · exact box_convex.isPreconnected.image sec sec_cont
  · exact (fiber_convex x).isPreconnected

theorem ordinary_preconnected :
    IsPreconnected {L : Fin 6 → ℝ | (∀ i, 0 < L i) ∧ (∀ i, angle L i ∈ Ioo 0 π)} := by
  let A : Six → Six := fun x => Real.arcosh ∘ x
  have hA : ContinuousOn A good := by
    apply continuousOn_pi.mpr
    intro i
    exact Real.continuousOn_arcosh.comp (continuous_apply i).continuousOn
      (fun x hx => (hx.1 i).le)
  suffices heq : {L : Six | (∀ i, 0 < L i) ∧ (∀ i, angle L i ∈ Ioo 0 π)} = A '' good by
    rw [heq]
    exact good_preconnected.image A hA
  ext L
  constructor
  · rintro ⟨hp,ho⟩
    refine ⟨Real.cosh ∘ L, ⟨fun i => cosh_gt (hp i),
      (angle_iff_disc hp 0).mp (ho 0)⟩, ?_⟩
    exact funext fun i => Real.arcosh_cosh (hp i).le
  · rintro ⟨x,hx,rfl⟩
    have hp (i) : 0 < A x i := Real.arcosh_pos (hx.1 i)
    refine ⟨hp,fun i => (angle_iff_disc hp i).mpr ?_⟩
    rw [show Real.cosh ∘ A x = x from funext fun j => Real.cosh_arcosh (hx.1 j).le]
    exact hx.2

end CFMPA.Local
