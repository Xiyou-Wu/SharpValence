import Lean_Code.Foundations.Annulus.Series

/-! R2. Exact angle identities for a triangle with side lengths a+b,
b+c and c+a, together with a bound at a change of radius scale. -/
namespace CFMP7.Winding.Radii
open Real Filter
open scoped Topology
noncomputable section

def corner (a b c : ℝ) := 2 * arctan (√(b*c/(a*(a+b+c))))

variable {a b c b' c' : ℝ}

theorem corner_swap (a b c : ℝ) : corner a b c = corner a c b := by
  unfold corner
  rw [mul_comm b c,add_right_comm a b c]

theorem corner_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < corner a b c :=
  mul_pos (by norm_num) (arctan_pos.mpr (by positivity))

theorem corner_mono (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b ≤ b') (k : c ≤ c') : corner a b c ≤ corner a b' c' := by
  have hb' := hb.trans_le h
  have hc' := hc.trans_le k
  apply mul_le_mul_of_nonneg_left (arctan_mono (sqrt_le_sqrt _)) (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul h k hc.le hb'.le
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a),
    mul_le_mul_of_nonneg_left h (show 0 ≤ a*c*c' by positivity),
    mul_le_mul_of_nonneg_left k (show 0 ≤ a*b*b' by positivity)]

theorem corner_small (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {e : ℝ} (h : b ≤ e*a) : corner a b c ≤ 2*arctan (√e) := by
  apply mul_le_mul_of_nonneg_left (arctan_mono (sqrt_le_sqrt _)) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h hc.le).trans (by
    rw [mul_assoc]
    have he := pos_of_mul_pos_left (hb.trans_le h) ha.le
    gcongr
    linarith)

private theorem half_angle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {s : ℝ} (hs : 0 < s) (h : s^2*(a+b+c) = a*b*c) :
    corner a b c = 2*arctan (s/a) := by
  have he : b*c/(a*(a+b+c)) = (s/a)^2 := by
    field_simp
    linarith only [h]
  rw [corner,he,sqrt_sq (by positivity)]

theorem corner_sum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    corner a b c + corner b c a + corner c a b = π := by
  let s := √(a*b*c/(a+b+c))
  have hs : 0 < s := by unfold s; positivity
  have h : s^2*(a+b+c) = a*b*c := by
    unfold s
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have hlt : s/a*(s/b) < 1 := by
    rw [div_mul_div_comm,div_lt_iff₀ (by positivity),one_mul]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ a+b+c by positivity)
    linarith only [h,show 0 < a*b*(a+b) by positivity]
  have he : (s/a + s/b) / (1-s/a*(s/b)) = (s/c)⁻¹ := by
    rw [div_eq_iff (sub_pos.mpr hlt).ne']
    field_simp
    linarith only [h]
  rw [half_angle ha hb hc hs h,half_angle hb hc ha hs (by linarith only [h]),
    half_angle hc ha hb hs (by linarith only [h]),← mul_add,arctan_add hlt,he,
    arctan_inv_of_pos (by positivity)]
  ring

theorem small_scale (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ (n:ℝ)*(6*arctan (√e)) < π := by
  have h : Continuous (fun e : ℝ => (n:ℝ)*(6*arctan (√e))) := by fun_prop
  have he : ∀ᶠ e in 𝓝 (0:ℝ), (n:ℝ)*(6*arctan (√e)) < π :=
    (h.tendsto 0).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1 ∧ (n:ℝ)*(6*arctan (√e)) < π := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,he.filter_mono nhdsWithin_le_nhds] with e h1 h2
    exact ⟨h1.1,h1.2,h2⟩
  exact ht.exists

end
end CFMP7.Winding.Radii
