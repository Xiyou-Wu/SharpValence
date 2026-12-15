import Lean_Code.Proofs.Volume.Clamp

/-! Quadratic comparison for the clamped paths of §10. -/
noncomputable section
namespace CFMPA.Volume
open Set

def model (k : I → I → ℝ) (x : Six) := (∑ i, ∑ j, k i j * (x i - x j)^2)/4

def slope (k : I → I → ℝ) (i : I) (x : Six) := ∑ j, k i j * (x i - x j)

def lapl (k : I → I → ℝ) (i j : I) (_ : Six) :=
  (if i = j then ∑ l, k i l else 0) - k i j

private theorem sum_slope (k : I → I → ℝ) (hk : ∀ i j, k i j = k j i) (x v : Six) :
    (∑ i, ∑ j, k i j * (2*(x i-x j)*(v i-v j)))/4 = ∑ i, slope k i x * v i := by
  let f := fun i j => k i j * (x i-x j) * v i
  have he (i j : I) : k i j * (2*(x i-x j)*(v i-v j)) = 2*f i j + 2*f j i := by
    unfold f
    rw [hk i j]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,slope,Finset.sum_mul]
  have h : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  rw [h]
  unfold f
  ring

theorem D_model (a b : ℝ) (k : I → I → ℝ) (hk : ∀ i j, k i j = k j i) :
    DAlong a b (model k) (slope k) := by
  refine ⟨by unfold model; fun_prop, ?_⟩
  intro x t v _ h
  rw [← sum_slope k hk]
  unfold model
  apply HasDerivWithinAt.div_const
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  apply HasDerivWithinAt.const_mul
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,Pi.pow_apply] using
    ((h i).sub (h j)).pow 2

theorem D_slope (a b : ℝ) (k : I → I → ℝ) (i : I) :
    DAlong a b (slope k i) (lapl k i) := by
  refine ⟨by unfold slope; fun_prop, ?_⟩
  intro x t v _ h
  have he : (∑ j, lapl k i j (x t)*v j) = ∑ j, k i j*(v i-v j) := by
    simp only [lapl,sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Finset.sum_mul]
  rw [he]
  exact HasDerivWithinAt.fun_sum (fun j _ => ((h i).sub (h j)).const_mul (k i j))

theorem DAlong.add {a b : ℝ} {F f : Six → ℝ} {G g : I → Six → ℝ}
    (hf : DAlong a b F G) (hg : DAlong a b f g) :
    DAlong a b (fun x => F x + f x) (fun i x => G i x + g i x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro x t v hx h
  simp only [add_mul,Finset.sum_add_distrib]
  exact (hf.2 x t v hx h).add (hg.2 x t v hx h)

theorem clip_model {a b : ℝ} {F : Six → ℝ} {G : I → Six → ℝ} {H : I → I → Six → ℝ}
    (k : I → I → ℝ) (hk : ∀ i j, k i j = k j i)
    (df : DAlong a b F G) (dg : ∀ i, DAlong a b (G i) (H i))
    (hH : ∀ x ∈ Box a b, ∀ i j, Extreme x i j → k i j ≤ H i j x)
    (hs : ∀ t ∈ Icc a b, ∀ i j, G i (diag t) = G j (diag t))
    {x : Six} (hx : x ∈ Box a b) :
    F x + model k x ≤ (∑ i, F (diag (x i))) / 6 := by
  have he := clip_compare (df.add (D_model a b k hk)) (fun i => (dg i).add (D_slope a b k i))
    (fun z hz i j hij => by
      simp only [lapl,if_neg hij.1,zero_sub]
      linarith only [hH z hz i j hij])
    (fun t ht i j => by simpa [slope,diag] using hs t ht i j) hx
  have hm (t : ℝ) : model k (diag t) = 0 := by simp [model,diag]
  simpa only [hm,add_zero] using he

def weights (i j : I) : ℝ := if i.val+j.val = 5 then -(44/125) else 21/100

theorem weights_symm (i j : I) : weights i j = weights j i := by
  unfold weights
  rw [Nat.add_comm]

set_option maxHeartbeats 600000 in
theorem weights_model (x : Six) : model weights x = (21/100 * Ua x - 44/125 * Uo x)/2 := by
  unfold model weights Ua Uo adj opp I
  norm_num [Fin.sum_univ_succ]
  ring!

end CFMPA.Volume
