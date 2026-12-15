import Lean_Code.Proofs.Global.LinkDisk

/-! R2 §3. Truncate a cone over a triangular disk relative to its base.
The three weights 3(1-t)uᵢ+t remain fixed. On each interval of constant
weights, shorten [0,r] to [0,min(r,1/3)]. -/
noncomputable section
namespace CFMPA.Corner.Cone
open Finset
open scoped Classical
abbrev Z := ↥(Set.Icc (0:ℝ) 1) × Δ
def t (z : Z) := z.1.val
def b (z : Z) (i : Fin 3) := 3 * (1 - t z) * z.2.val i + t z
def r (z : Z) := min (b z 0) (min (b z 1) (b z 2))
def den (z : Z) := max 1 (3 * r z)
def a (z : Z) := t z / den z

theorem t0 (z : Z) : 0 ≤ t z := z.1.property.1
theorem t1 (z : Z) : t z ≤ 1 := z.1.property.2
theorem bsum (z : Z) : ∑ i, b z i = 3 := by
  simp only [b,sum_add_distrib,← mul_sum,z.2.property.2,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem tr (z : Z) : t z ≤ r z := by
  have h (i) : t z ≤ b z i :=
    le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (t1 z)))
      (z.2.property.1 i))
  exact le_min (h _) (le_min (h _) (h _))

theorem rb (z : Z) (i) : r z ≤ b z i := by
  fin_cases i <;> simp [r]

theorem r1 (z : Z) : r z ≤ 1 := by
  have h := bsum z
  rw [Fin.sum_univ_three] at h
  linarith [rb z 0, rb z 1, rb z 2]

theorem den_pos (z : Z) : 0 < den z := lt_max_of_lt_left one_pos
theorem a0 (z : Z) : 0 ≤ a z := div_nonneg (t0 z) (den_pos z).le
theorem at' (z : Z) : a z ≤ t z := div_le_self (t0 z) (le_max_left _ _)
theorem a1 (z : Z) : a z ≤ 1 / 3 := by
  apply (div_le_iff₀ (den_pos z)).mpr
  linarith [show 3 * r z ≤ den z from le_max_right _ _, tr z]

theorem sum_coord (z : Z) (v : ℝ) : ∑ i, (b z i - v) = 3 * (1 - v) := by
  rw [sum_sub_distrib,bsum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def lift (z : Z) (v : ℝ) (hv : 0 ≤ v) (hr : v ≤ r z) (h1 : v < 1) : Z :=
  (⟨v,hv,h1.le⟩,⟨fun i => (b z i - v) / (3 * (1 - v)),
    fun i => div_nonneg (sub_nonneg.mpr (hr.trans (rb _ _))) (by linarith),
    by rw [← sum_div,sum_coord,div_self (by linarith)]⟩)

theorem lift_b (z : Z) (v hv hr h1) (i) : b (lift z v hv hr h1) i = b z i := by
  change 3 * (1 - v) * ((b z i - v) / (3 * (1 - v))) + v = _
  rw [mul_div_cancel₀ _ (by linarith)]
  ring

theorem eq_iff (z w : Z) : (t z = t w ∧ b z = b w) ↔
    t z = t w ∧ (t z = 1 ∨ z.2 = w.2) := by
  constructor
  · rintro ⟨h,hb⟩
    refine ⟨h,or_iff_not_imp_left.mpr fun hn => Subtype.ext (funext fun i => ?_)⟩
    have H := congrFun hb i
    simp only [b,← h,add_left_inj] at H
    exact mul_left_cancel₀ (by intro hh; apply hn; linarith) H
  · rintro ⟨h,he|he⟩ <;> refine ⟨h,funext fun i => ?_⟩ <;> simp [b,← h,he]

def cut (z : Z) := lift z (a z) (a0 z) ((at' z).trans (tr z)) (by linarith [a1 z])
theorem cut_b (z : Z) : b (cut z) = b z := funext (lift_b z _ _ _ _)
theorem cut_t (z : Z) : t (cut z) = a z := rfl
theorem cut_cap (z : Z) : t (cut z) ≤ 1 / 3 := a1 z
theorem cut_ker (z w : Z) : cut z = cut w ↔ t z = t w ∧ (t z = 1 ∨ z.2 = w.2) := by
  rw [← eq_iff]
  constructor
  · intro h
    have hb := (cut_b z).symm.trans ((congrArg b h).trans (cut_b w))
    have ht := congrArg t h
    simp only [cut_t,a,den,r,hb] at ht
    exact ⟨(div_left_inj' (den_pos w).ne').mp ht,hb⟩
  · rintro ⟨ht,hb⟩
    have hh : a z = a w := by simp only [a,den,r,hb,ht]
    exact Prod.ext (Subtype.ext hh) (Subtype.ext (by
      funext i
      simp only [cut,lift,hb,hh]))

theorem cut_zero (z : Z) (hz : t z = 0) : cut z = z := by
  have he := (eq_iff (cut z) z).mp ⟨by simp [cut_t,a,hz],cut_b z⟩
  exact Prod.ext (Subtype.ext he.1) (he.2.resolve_left (by linarith [cut_cap z]))

theorem cut_zero_iff (z : Z) : t (cut z) = 0 ↔ t z = 0 := by
  simp [cut_t,a,(den_pos z).ne']

theorem cut_cont : Continuous cut := by
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have hb (i) : Continuous (fun z => b z i) := (Continuous.mul (continuous_const.mul (continuous_const.sub ht)) ((Hinge.cont_coord i).comp continuous_snd)).add ht
  have hd : Continuous den := by unfold den r; fun_prop
  have ha : Continuous a := ht.div hd (fun z => (den_pos z).ne')
  apply Continuous.prodMk (ha.subtype_mk _)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((hb i).sub ha).div (continuous_const.mul (continuous_const.sub ha))
    (fun z => by linarith [a1 z])

theorem cut_surj (z : Z) (hz : t z ≤ 1 / 3) : ∃ w, cut w = z := by
  let v := t z * den z
  have h0 : 0 ≤ v := mul_nonneg (t0 z) (den_pos z).le
  have hr : v ≤ r z := by
    unfold v den
    rcases max_choice 1 (3 * r z) with h|h
    · simpa [h] using tr z
    · rw [h]
      nlinarith [tr z, t0 z]
  have hw : ∃ w, t w = v ∧ b w = b z := by
    rcases (hr.trans (r1 z)).eq_or_lt with he|hl
    · let w : Z := (⟨v,h0,he.le⟩,z.2)
      refine ⟨w,rfl,funext fun i => ?_⟩
      change 3 * (1 - v) * _ + v = _
      rw [he,sub_self,mul_zero,zero_mul,zero_add]
      have h := bsum z
      rw [Fin.sum_univ_three] at h
      fin_cases i <;> linarith! [rb z 0, rb z 1, rb z 2]
    · exact ⟨lift z v h0 hr hl,rfl,funext (lift_b z v h0 hr hl)⟩
  obtain ⟨w,ht,hb⟩ := hw
  refine ⟨w,?_⟩
  have hd : den w = den z := by simp only [den,r,hb]
  have hh : t (cut w) = t z := by
    rw [cut_t,a,ht,hd]
    exact mul_div_cancel_right₀ _ (den_pos z).ne'
  exact Prod.ext (Subtype.ext hh)
    (((eq_iff _ _).mp ⟨hh,(cut_b w).trans hb⟩).2.resolve_left (by linarith))

end CFMPA.Corner.Cone
