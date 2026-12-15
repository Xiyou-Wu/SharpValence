import Lean_Code.Proofs.Quant.Limit
import Lean_Code.Proofs.Quant.Split

/-! R2 §8, lines 1857–1923. All estimates are over arbitrary families of
disjoint disks. The angular and radial families may be chosen separately. -/
noncomputable section
namespace CFMPA.LengthBudget
open CFMPA.Quant CFMP7.Annulus Real Finset Metric
variable {ι : Type} {L d : ℝ} {z : ι → ℂ} {r : ι → ℝ}

theorem area (hl : 0 < L) (hr : ∀ i, 0 < r i)
    (band : ∀ i, 1 ≤ ‖z i‖ - r i ∧ ‖z i‖ + r i ≤ exp L)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (z i) (r i)) (ball (z j) (r j))) :
    (∀ i, 0 ≤ halfWidth z r i) ∧
    ∀ s : Finset ι, ∑ i ∈ s, charge (halfWidth z r i) ≤ L := by
  have hs (i) : r i < ‖z i‖ := by linarith [(band i).1]
  refine ⟨fun i => div_nonneg (width_nonneg (hr i).le (hs i)) (by norm_num),fun s => ?_⟩
  have hp := plane_packing (S := s) hl (fun i _ => hr i)
    (fun i _ => band i) (fun i _ j _ => disj i j)
  exact total_of_disk_integrals (S := s) (fun i _ => ⟨(hr i).le,hs i⟩) (fun i _ => rfl) hp

theorem lower (hd : 7 ≤ d) (hl : 0 < L) (hr : ∀ i, 0 < r i)
    (band : ∀ i, 1 ≤ ‖z i‖ - r i ∧ ‖z i‖ + r i ≤ exp L)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (z i) (r i)) (ball (z j) (r j)))
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (cost : ∀ s : Finset ι, ∑ i ∈ s, (b i)^2 ≤ d*(1+Astar))
    (ang : π ≤ ∑' i, b i * spread (halfWidth z r i)) :
    2.98 < d*L ∧ π^2/(2*(1+Astar)) ≤ d*L := by
  obtain ⟨hw,hp⟩ := area hl hr band disj
  have hd' : 0 < d := by linarith
  have ha : 0 < 1 + Astar := by norm_num [Astar]
  have h : (∑' i, b i * spread (halfWidth z r i)) ≤ √(d*(1+Astar)*(2*L)) := by
    refine Real.tsum_le_of_sum_le (fun i => mul_nonneg (hb i) (spread_nonneg (hw i))) ?_
    intro s
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    apply le_trans (sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (fun i _ => sq_nonneg (b i)) (fun i _ => sq_nonneg (spread (halfWidth z r i)))
      (fun _ _ => by ring))
    refine mul_le_mul (cost s) ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    apply le_trans (sum_le_sum (s := s) fun i _ => spread_sq (hw i))
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hp s) (by norm_num)
  have he : π^2/(2*(1+Astar)) ≤ d*L := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_le_sq₀ pi_pos.le (sqrt_nonneg _) |>.mpr (ang.trans h),
      sq_sqrt (by positivity : 0 ≤ d*(1+Astar)*(2*L))]
  refine ⟨lt_of_lt_of_le ?_ he,he⟩
  rw [lt_div_iff₀ (by positivity)]
  unfold Astar
  nlinarith only [pi_gt_d6]

def C (t : ℝ) := 1 + t^2/(6*(1-t^2))

theorem radial_one {q t : ℝ} (h : ℝ) (h0 : 0 ≤ q) (hq : 4*q ≤ t) (ht : t < 1) :
    4*(q*h) ≤ charge h + 8*C t*q^2 := by
  have hw : 4*q < 1 := hq.trans_lt ht
  have hy := radial (t := 2*(4*q)) (by linarith) (by linarith) (2*h)
  change _ ≤ 4 * f (2*(4*q)/2) at hy
  rw [show 2*(4*q)/2 = 4*q by ring,CFMP7.Annulus.B,show 2*h/2 = h by ring] at hy
  have h2 : (4*q)^2 ≤ t^2 := by nlinarith
  have hp : 0 < 1-t^2 := by nlinarith
  have h3 : (4*q)^4 / (6*(1-(4*q)^2)) ≤ (t^2/(6*(1-t^2)))*(4*q)^2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (4*q))]
  unfold charge C
  linarith only [hy,h3,f_upper (x := 4*q) (by positivity) hw]

theorem upper (hd : 7 ≤ d) (hl : 0 < L) (hr : ∀ i, 0 < r i)
    (band : ∀ i, 1 ≤ ‖z i‖ - r i ∧ ‖z i‖ + r i ≤ exp L)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (z i) (r i)) (ball (z j) (r j)))
    (q : ι → ℝ) (ring : Set ι) [DecidablePred (· ∈ ring)] (hq : ∀ i, 0 ≤ q i)
    (h1 : ∀ i ∈ ring, q i ≤ 1/d)
    (h2 : ∀ i ∉ ring, q i ≤ 0.34/d)
    (r1 : ∀ s : Finset ι, ∑ i ∈ s.filter (· ∈ ring), (q i)^2 ≤ 1/d)
    (r2 : ∀ s : Finset ι, ∑ i ∈ s.filter (· ∉ ring), (q i)^2 ≤ 2*1.028/d)
    (rad : L ≤ 2 * ∑' i, q i * halfWidth z r i) :
    d*L ≤ 1687904/66975 ∧ d*L < 25.21 := by
  obtain ⟨hw,hp⟩ := area hl hr band disj
  have hd' : 0 < d := by linarith
  have h : (∑' i, q i * halfWidth z r i) ≤
      (L + 8*C (4/7)*(1/d) + 8*C (34/175)*(2*1.028/d))/4 := by
    refine Real.tsum_le_of_sum_le (fun i => mul_nonneg (hq i) (hw i)) ?_
    intro s
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
    have hA := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) hd
    have hB := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.34) (by norm_num) hd
    have h₁ := Finset.sum_le_sum (s := s.filter (· ∈ ring)) fun i hi =>
      radial_one (t := 4/7) (halfWidth z r i) (hq i)
        (by linarith [(h1 i (mem_filter.mp hi).2).trans hA]) (by norm_num)
    have h₂ := Finset.sum_le_sum (s := s.filter (· ∉ ring)) fun i hi =>
      radial_one (t := 34/175) (halfWidth z r i) (hq i)
        (by linarith [(h2 i (mem_filter.mp hi).2).trans hB]) (by norm_num)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h₁ h₂
    have hw' := add_le_add h₁ h₂
    rw [← mul_add,sum_filter_add_sum_filter_not,add_add_add_comm,sum_filter_add_sum_filter_not] at hw'
    linarith only [hw',hp s,mul_le_mul_of_nonneg_left (r1 s)
      (by norm_num [C] : 0 ≤ 8*C (4/7)),mul_le_mul_of_nonneg_left (r2 s)
      (by norm_num [C] : 0 ≤ 8*C (34/175))]
  have hh := rad.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  norm_num [C] at hh
  field_simp at hh
  constructor <;> linarith

end CFMPA.LengthBudget
