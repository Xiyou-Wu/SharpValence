import Lean_Code.Proofs.Volume.StraightData

/-! The adjusted projective weights are nonnegative. Every non-heavy
wall is strictly separated unless the support is a single wall. -/
noncomputable section
namespace CFMPA.Straight
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open scoped Classical

variable {I : Type} {n : I → V4} (hn : WallNormals n)
  (hlt : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1)
  (L : Idx → I) (f : Cell → wallRegion n) (x : Cell)

theorem other_slot {a : I} (ha : mass L x a < 1) : ∃ i, L i ≠ a ∧ 0 < x.val i := by
  by_contra! h
  apply ha.not_ge
  rw [← x.property.total,mass]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact h _ ‹_›

include hn

theorem base_upper (a : I) : lorentz (base L f x) (n a) ≤ 2*mass L x a-1 := by
  rw [base,lorentz_add,lorentz_scale,mix_dot]
  refine (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (over_nonneg L x) ((f x).property a))).trans ?_
  unfold mass
  rw [← x.property.total,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : L i = a
  · rw [if_pos h,h,hn.1]
    ring_nf
    exact le_rfl
  rw [if_neg h]
  linarith only [mul_le_mul_of_nonneg_left (hn.2 _ _ h).1 (x.property.nonneg i)]

theorem corr_lower {a : I} (ha : 1/2 < mass L x a) :
    1 - mass L x a ≤ mass L x a + corr L f x a := by
  have he : excess (mass L x a) = 2*mass L x a-1 :=
    max_eq_left (by linarith)
  have he' : 0 ≤ min 1 (3*(2*mass L x a-1)) := le_min (by norm_num) (by linarith)
  simp only [corr,he]
  linarith only [mul_nonneg he' (sub_nonneg.mpr (base_upper hn L f x a))]

theorem weight_nonneg (i) : 0 ≤ weight L f x i := by
  apply mul_nonneg (x.property.nonneg i)
  by_cases h : 1/2 < mass L x (L i)
  · rw [max_eq_left h.le,← neg_le_iff_add_nonneg',le_div_iff₀ (by linarith : 0 < mass L x (L i))]
    linarith [corr_lower hn L f x h,mass_upper L x (L i)]
  rw [corr_zero L f x (le_of_not_gt h),zero_div]
  norm_num

theorem dominant {a : I} (ha : 1/2 < mass L x a) : lorentz (raw L f x) (n a) ≤ 0 := by
  rw [raw_heavy L f x ha,lorentz_add,lorentz_scale,hn.1,mul_one]
  have he : excess (mass L x a) = 2*mass L x a-1 := max_eq_left (by linarith)
  simp only [corr,he]
  have h := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (3*(2*mass L x a-1)))
    (sub_nonneg.mpr (base_upper hn L f x a))
  linarith only [h]

theorem raw_plane {a : I} (ha : 2/3 ≤ mass L x a) : lorentz (raw L f x) (n a) = 0 := by
  rw [raw_heavy L f x (show 1/2 < mass L x a by linarith),lorentz_add,lorentz_scale,hn.1]
  have he : 1 ≤ 3 * excess (mass L x a) := by
    unfold excess
    linarith only [ha,le_max_left (2*mass L x a-1) (0:ℝ)]
  simp only [corr,min_eq_left he]
  ring

theorem other_bound {a b : I} (ha : 1/2 < mass L x a) (_hne : a ≠ b) :
    lorentz (raw L f x) (n b) ≤
      (mass L x a + corr L f x a) * lorentz (n a) (n b) + (1 - mass L x a) := by
  have hu : lorentz (mix n L x.val) (n b) ≤
      mass L x a * lorentz (n a) (n b) + (1-mass L x a) := by
    rw [mix_dot,mass,← x.property.total,Finset.sum_mul,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : L i = a
    · simp [h]
    rw [if_neg h]
    by_cases h' : L i = b
    · simp [h',hn.1]
    linarith only [mul_le_mul_of_nonneg_left (hn.2 _ _ h').1 (x.property.nonneg i),
      x.property.nonneg i]
  rw [raw_heavy L f x ha,base,lorentz_add,lorentz_add,lorentz_scale,lorentz_scale]
  linarith only [hu,mul_nonpos_of_nonneg_of_nonpos (over_nonneg L x) ((f x).property b)]

theorem raw_wall (b : I) : lorentz (raw L f x) (n b) ≤ 0 := by
  by_cases h : ∀ a, mass L x a ≤ 1/2
  · rw [raw_light L f x h]
    linarith [base_upper hn L f x b,h b]
  push Not at h
  obtain ⟨a,ha⟩ := h
  by_cases hh : a = b
  · subst b; exact dominant hn L f x ha
  have hc := corr_lower hn L f x ha
  have hm := mass_upper L x a
  linarith only [other_bound hn L f x ha hh,hc,
    mul_le_mul_of_nonneg_left (hn.2 _ _ hh).1
      (show 0 ≤ mass L x a + corr L f x a by linarith)]

include hlt

theorem strict_light (h : ∀ a, mass L x a ≤ 1/2) (a : I) :
    lorentz (raw L f x) (n a) < 0 := by
  rw [raw_light L f x h,base,over_zero L x (fun b => by linarith [h b]),zero_smul,add_zero,mix_dot]
  refine lt_of_lt_of_le (b:=2*mass L x a-1) ?_ (by linarith [h a])
  obtain ⟨i,hi,hx⟩ := other_slot L x (show mass L x a < 1 by linarith [h a])
  rw [mass,← x.property.total,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,?_⟩
  · intro j _
    by_cases hj : L j = a
    · rw [if_pos hj,hj,hn.1]
      linarith
    rw [if_neg hj]
    linarith only [mul_le_mul_of_nonneg_left (hn.2 _ _ hj).1 (x.property.nonneg j)]
  · rw [if_neg hi]
    linarith only [mul_lt_mul_of_pos_left (hlt _ _ hi) hx]

theorem strict_slot (h : capWeight L x = 0) :
    ∃ i, 0 < weight L f x i ∧ lorentz (raw L f x) (n (L i)) < 0 := by
  by_cases hh : ∀ a, mass L x a ≤ 1/2
  · obtain ⟨i,_,hx⟩ := other_slot L x (show mass L x (L 0) < 1 by linarith [hh (L 0)])
    exact ⟨i,by simpa [weight,corr_zero L f x (hh _)] using hx,strict_light hn hlt L f x hh _⟩
  push Not at hh
  obtain ⟨a,ha⟩ := hh
  have hm : mass L x a < 1 := by
    by_contra! he
    exact (over_pos L x (show 2/3 < mass L x a by linarith)).ne' h
  obtain ⟨i,hi,hx⟩ := other_slot L x hm
  have hc := corr_lower hn L f x ha
  have hb : mass L x (L i) ≤ 1/2 := by linarith [mass_pair L x hi]
  refine ⟨i,by simpa [weight,corr_zero L f x hb] using hx,?_⟩
  linarith only [other_bound hn L f x ha hi.symm,hc,
    mul_lt_mul_of_pos_left (hlt _ _ hi.symm)
      (show 0 < mass L x a + corr L f x a by linarith)]

end CFMPA.Straight
