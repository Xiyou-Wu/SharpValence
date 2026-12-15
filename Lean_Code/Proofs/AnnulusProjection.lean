import Lean_Code.Proofs.AnnulusPaths

/-! R2 6.3, the projection estimate with the linear gain at both
endpoints of each pair. The two sides need only agree in terminal mass. -/
noncomputable section
namespace CFMPA.Annulus.Flow
open CFMPA.Quant Finset Real
open scoped Classical
variable {J U I B : Type} [Fintype I] [Fintype U] [Fintype J]
variable {F : Flow J U I B} {L γ δ : ℝ} {h T : J → ℝ} {z : J → ℂ} {d t : B → ℝ} {a : B → ℂ}

theorem two_costs (hg : 0 ≤ γ) (hd : F.μ * (√(1+γ^2)-1) ≤ δ) (hh : ∀ j, 0 ≤ h j)
    (r : I → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    (∑ j, F.count j*(2*F.μ*γ*spread (h j)-2*δ*h j)) ≤
      F.μ * (∑ i, ∑ k, (γ*spread (h (F.endpt i k)) +
        (1-lam γ r true k i)*h (F.endpt i k))) +
      F.μ * (∑ i, ∑ k, (γ*spread (h (F.endpt i k)) +
        (1-lam γ r false k i)*h (F.endpt i k))) := by
  rw [count_sum,← mul_add,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro k _
  have hx := hh (F.endpt i k)
  linarith only [mul_le_mul_of_nonneg_right hd hx,
    mul_le_mul_of_nonneg_right (lam_sum hg r hr i k) (mul_nonneg F.hμ.le hx)]

def rate (F : Flow J U I B) (δ : ℝ) (j : J) := 2*F.mass true j + 2*F.count j*δ
def gain (F : Flow J U I B) (γ : ℝ) (j : J) := 2*F.count j*F.μ*γ

theorem Travel.projection (H : Travel F L h T z d t a)
    (hg : 0 ≤ γ) (hd : F.μ * (√(1+γ^2)-1) ≤ δ)
    (hh : ∀ j, 0 ≤ h j) (hm : F.mass true = F.mass false)
    (one : ∑ j, F.mass true j = 1) :
    Pay d (fun v => F.w γ (F.direction T z) v / 2)
      (L - ∑ j, (F.rate δ j*h j - F.gain γ j*spread (h j))) := by
  apply ((H.side hg true).add (H.side hg false)).change
  · intro v; unfold w coeff; ring
  have hc := two_costs hg hd hh (F.direction T z) (F.direction_bound T z)
  have he : (∑ j, F.mass true j * (along L true (T j)-h j)) +
      (∑ j, F.mass false j * (along L false (T j)-h j)) +
      (∑ j, (F.rate δ j*h j - F.gain γ j*spread (h j))) +
      (∑ j, F.count j*(2*F.μ*γ*spread (h j)-2*δ*h j)) = L := by
    rw [← hm,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ j, F.mass true j*L := by
        apply sum_congr rfl
        intro j _
        simp only [rate,gain,along,if_true,Bool.false_eq_true,if_false]
        ring
      _ = _ := by rw [← sum_mul,one,one_mul]
  unfold payoff
  linarith only [hc,he]

theorem Travel.projection_sum (H : Travel F L h T z d t a)
    (hg : 0 ≤ γ) (hd : F.μ * (√(1+γ^2)-1) ≤ δ)
    (hh : ∀ j, 0 ≤ h j) (hm : F.mass true = F.mass false)
    (one : ∑ j, F.mass true j = 1)
    (hs : Summable (fun v => F.w γ (F.direction T z) v * d v)) :
    L ≤ (∑ j, (F.rate δ j*h j - F.gain γ j*spread (h j))) +
      (∑' v, F.w γ (F.direction T z) v * d v) := by
  rw [add_comm,← sub_le_iff_le_add]
  apply (H.projection hg hd hh hm one).bound
  intro u
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun v => F.w γ (F.direction T z) v * d v)
    (fun _ _ => le_of_eq (by ring))) ?_
  apply hs.sum_le_tsum
  intro v _
  apply mul_nonneg _ (H.hd _)
  have he (s : Bool) (u : U) : 0 ≤ F.enter s u v := by
    unfold enter indicator
    have := F.ip s u v
    split <;> linarith
  have hl (s : Bool) (u : U) (j : J) : 0 ≤ F.leave s u j v := by
    unfold leave indicator
    have := F.op s u j v
    split <;> linarith
  have hw (s : Bool) : 0 ≤ F.coeff γ (F.direction T z) s v := by
    unfold coeff b0 bc
    apply mul_nonneg (by norm_num)
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact sum_nonneg fun u _ => sum_nonneg fun j _ =>
        mul_nonneg (F.pos _ _ _) (add_nonneg (he _ _) (hl _ _ _))
    · exact sum_nonneg fun i _ => sum_nonneg fun _ _ => mul_nonneg F.hμ.le (he _ _)
    · exact sum_nonneg fun i _ => sum_nonneg fun k _ =>
        mul_nonneg (sqrt_nonneg _) (mul_nonneg F.hμ.le (hl _ _ _))
  exact add_nonneg (hw _) (hw _)

end CFMPA.Annulus.Flow
