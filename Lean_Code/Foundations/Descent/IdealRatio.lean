import Lean_Code.Foundations.Descent.IdealRay

/-! R1 §7. Cross-ratio rigidity on a subset of the two-sphere.
Normalize the null lifts by a scalar depending on a single endpoint. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

variable {J : Type}

def CrossRatios (r : J → J → ℝ) : Prop :=
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    r i j * r k l = r i k * r j l

theorem ratio_weights {r : J → J → ℝ} (pos : ∀ i j, i ≠ j → 0 < r i j)
    (sym : ∀ i j, r i j = r j i) (cross : CrossRatios r)
    {a b c : J} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ t : J → ℝ, (∀ i, 0 < t i) ∧ ∀ i j, i ≠ j → r i j = t i * t j := by
  classical
  have p := pos a b ab
  have q := pos a c ac
  have s := pos b c bc
  let k := Real.sqrt (r a b * r a c / r b c)
  have hk : 0 < k := by unfold k; positivity
  have eq : k^2 = r a b * r a c / r b c := Real.sq_sqrt (by positivity)
  have step (i : J) (hi : a ≠ i) (hb : b ≠ i) :
      r b i * r a c = r b c * r a i := by
    by_cases h : i = c
    · rw [h]
    · rw [sym a c,sym a i]
      exact cross b i c a hb bc ab.symm h hi.symm ac.symm
  have step' (i j : J) (hi : a ≠ i) (hj : a ≠ j) (hb : b ≠ i) (hij : i ≠ j) :
      r i j * k^2 = r a i * r a j := by
    rw [eq]
    by_cases h : j = b
    · subst j
      rw [sym i b]
      field_simp
      exact step i hi hb
    · have h1 := cross i j b a hij hb.symm hi.symm h hj.symm ab.symm
      rw [sym b a,sym i b,sym j a] at h1
      field_simp
      linear_combination r a c * h1 + r a j * (step i hi hb)
  let t (i : J) := if a = i then k else r a i / k
  refine ⟨t,fun i => ?_,fun i j hij => ?_⟩
  · unfold t
    split
    · exact hk
    · next h => exact div_pos (pos a i h) hk
  unfold t
  by_cases hi : a = i
  · subst i
    rw [if_pos rfl,if_neg hij,mul_div_cancel₀ _ hk.ne']
  by_cases hj : a = j
  · subst j
    rw [if_pos rfl,if_neg hi,div_mul_cancel₀ _ hk.ne',sym i a]
  rw [if_neg hi,if_neg hj,div_mul_div_comm,← pow_two,eq_div_iff (pow_ne_zero _ hk.ne')]
  by_cases hb : b = i
  · subst i
    rw [sym b j,mul_comm (r a b)]
    exact step' j b hj hi hij hij.symm
  · exact step' i j hi hj hb hij

theorem light_strict {u v : Space} (hu : ∑ j, (u j)^2 = 1)
    (hv : ∑ j, (v j)^2 = 1) (ne : u ≠ v) : lorentz (light u) (light v) < 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have h : 0 < ∑ j, (u j-v j)^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  change -(1*1)+u 0*v 0 + u 1*v 1 + u 2*v 2 < 0
  rw [Fin.sum_univ_three] at hu hv h
  nlinarith

def distortion (u v : J → Space) (i j : J) :=
  lorentz (light (u i)) (light (u j)) / lorentz (light (v i)) (light (v j))

theorem same_products {u v : J → Space}
    (hu : ∀ i, ∑ j, (u i j)^2 = 1) (hv : ∀ i, ∑ j, (v i j)^2 = 1)
    (iu : Function.Injective u) (iv : Function.Injective v) (cross : CrossRatios (distortion u v))
    {a b c : J} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ t : J → ℝ, (∀ i, 0 < t i) ∧ ∀ i j,
      lorentz (t i • light (v i)) (t j • light (v j)) = lorentz (light (u i)) (light (u j)) := by
  have pos (i j : J) (h : i ≠ j) : 0 < distortion u v i j :=
    div_pos_of_neg_of_neg (light_strict (hu i) (hu j) (iu.ne h))
      (light_strict (hv i) (hv j) (iv.ne h))
  have sym (i j) : distortion u v i j = distortion u v j i := by
    unfold distortion
    rw [lorentz_swap (light (u i)),lorentz_swap (light (v i))]
  obtain ⟨t,hp,ht⟩ := ratio_weights pos sym cross ab ac bc
  refine ⟨t,hp,fun i j => ?_⟩
  rw [lorentz_scale,lorentz_swap _ (_ • _),lorentz_scale,lorentz_swap (light (v j)),← mul_assoc]
  by_cases he : i = j
  · subst j
    rw [light_null (hu i),light_null (hv i),mul_zero]
  · rw [← ht i j he,distortion,div_mul_cancel₀ _ (light_strict (hv i) (hv j) (iv.ne he)).ne]

end
end CFMP7.Descent.Rigidity
