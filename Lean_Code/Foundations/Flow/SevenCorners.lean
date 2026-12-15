import Lean_Code.Foundations.Flow.SevenCode

/-! For seven rays the critical examples of the Gram ratio occur at
    extreme spoke lengths. A bilinear lower support suffices to check
    the sixteen corners without inequalities involving radicals. -/
namespace CFMP7.Flow.SevenCode
open Ball Annulus Real Finset Winding
noncomputable section

def L (a b d : ℝ) := a+b+d-1 + (b-1)*(d-1)/2

variable {a b c d e f : ℝ}

theorem lower (ha : 51/2 ≤ a) (hb : b ∈ Set.Icc (1:ℝ) 7)
    (hd : d ∈ Set.Icc (1:ℝ) 7) :
    0 < L a b d ∧ L a b d ^ 2 ≤ Gram.face a b d := by
  have hp := mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hd.1)
  have hr := mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hd.1)
  have hq : 0 ≤ a-1-b-d-(b-1)*(d-1)/4 := by linarith [hb.2,hd.2]
  unfold L Gram.face
  exact ⟨by linarith [hb.1,hd.1],by linarith only [mul_nonneg hp hq]⟩

private def G (a b c d e : ℝ) := 31*L a b d*L a c e - 50*Gram.num a b c d e 1

private theorem ends (g : ℝ → ℝ) {x : ℝ} (h : x ∈ Set.Icc (1:ℝ) 7)
    (neg : g x < 0) (lin : 6*g x = (7-x)*g 1+(x-1)*g 7) :
    ∃ z, (z = 1 ∨ z = 7) ∧ g z < 0 := by
  by_cases h1 : g 1 < 0
  · exact ⟨1,.inl rfl,h1⟩
  refine ⟨7,.inr rfl,?_⟩
  by_contra! h7
  linarith only [neg,lin,mul_nonneg (sub_nonneg.mpr h.2) (le_of_not_gt h1),
    mul_nonneg (sub_nonneg.mpr h.1) h7]

set_option maxHeartbeats 1500000 in
private theorem corners (ha : 51/2 ≤ a) (hb : b ∈ Set.Icc (1:ℝ) 7)
    (hc : c ∈ Set.Icc (1:ℝ) 7) (hd : d ∈ Set.Icc (1:ℝ) 7) (he : e ∈ Set.Icc (1:ℝ) 7) :
    0 ≤ G a b c d e := by
  by_contra! hn
  obtain ⟨u,hu,h1⟩ := ends (fun x => G a x c d e) hb hn (by unfold G L Gram.num; ring)
  obtain ⟨v,hv,h2⟩ := ends (fun x => G a u x d e) hc h1 (by unfold G L Gram.num; ring)
  obtain ⟨w,hw,h3⟩ := ends (fun x => G a u v x e) hd h2 (by unfold G L Gram.num; ring)
  obtain ⟨z,hz,h4⟩ := ends (fun x => G a u v w x) he h3 (by unfold G L Gram.num; ring)
  clear h1 h2 h3 hn
  unfold G L Gram.num at h4
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;>
    linarith only [h4,ha,sq_nonneg (a-51/2)]

theorem upper (ha : 51/2 ≤ a) (hb : b ∈ Set.Icc (1:ℝ) 7)
    (hc : c ∈ Set.Icc (1:ℝ) 7) (hd : d ∈ Set.Icc (1:ℝ) 7) (he : e ∈ Set.Icc (1:ℝ) 7)
    (hf : 1 ≤ f) :
    Gram.num a b c d e f ≤ 31/50 * L a b d * L a c e := by
  have hh := corners ha hb hc hd he
  unfold G Gram.num at hh
  unfold Gram.num
  linarith only [hh,mul_nonneg (show 0 ≤ a^2-1 by nlinarith) (sub_nonneg.mpr hf)]

end
end CFMP7.Flow.SevenCode
