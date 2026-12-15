import Lean_Code.Proofs.Differences
import Lean_Code.Proofs.Local.Asymptotic
import Lean_Code.Proofs.Volume.Taylor

/-! R2 Theorem 1.5: all adjacent minimum differences have the same
uniform leading term. The proof uses the integrated local expansion twice. -/
noncomputable section
namespace CFMPA.Change
open CFMPA.Family CFMPA.Global CFMPA.Local CFMP7 CFMP7.Spec Real

private theorem leading_gap {ρ B r s v : ℝ} (h : Volume.TaylorBound ρ B) (b : ℝ)
    (hr : 0 < r) (hs : r ≤ ρ) (hs₀ : 0 < s) (hv₀ : 0 < v) (hs₁ : s ≤ r) (hv₁ : v ≤ r) :
    |gap b s v - (s^2-v^2)^2/8| ≤ 12*B*r^6 := by
  let x : Cell.Six := ![s,v,v,v,v,s]
  let y : Cell.Six := ![s,s,v,v,v,v]
  have hx := Volume.cov_expansion (cov_cont b).continuousOn (cov_deriv b) h hr hs
    (x:=x) (by intro i; fin_cases i <;> first | exact hs₀ | exact hv₀)
    (by intro i; fin_cases i <;> first | exact hs₁ | exact hv₁)
  have hy := Volume.cov_expansion (cov_cont b).continuousOn (cov_deriv b) h hr hs
    (x:=y) (by intro i; fin_cases i <;> first | exact hs₀ | exact hv₀)
    (by intro i; fin_cases i <;> first | exact hs₁ | exact hv₁)
  have e : Volume.sq x / 2 + 2*Volume.Q x - (Volume.sq y / 2 + 2*Volume.Q y) =
      (s^2-v^2)^2/8 := by
    simp only [Volume.sq, Volume.Q, Volume.opp, Volume.adj, Fin.sum_univ_succ, x, y]
    ring!
  change |cov b x - cov b y - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [e, abs_le.mp hx, abs_le.mp hy]

private theorem sq_error {s a C r : ℝ} (hs : 0 < s) (ha : 0 < a) (hsr : s ≤ r)
    (har : a ≤ r) (hc : 0 < C) (hr : r ≤ 1) (he : |s/a - 1| ≤ C*r^4 + r^2) :
    |s^2 - a^2| ≤ 2*(C+1)*r^4 := by
  have hp := hs.trans_le hsr
  have hb : |s/a-1| ≤ (C+1)*r^2 := by
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hr
      (by decide : 2 ≤ 4)) hc.le
    linarith
  rw [show s^2-a^2=(s/a-1)*a*(s+a) by field_simp; ring, abs_mul, abs_mul,
    abs_of_pos ha, abs_of_pos (add_pos hs ha)]
  exact (mul_le_mul (mul_le_mul hb har ha.le (by positivity)) (add_le_add hsr har)
    (by positivity) (by positivity)).trans_eq (by ring)

private theorem fourth_error {s v a d C r : ℝ} (hc : 0 < C) (hr : 0 < r)
    (hs : 0 < s) (hv : 0 < v) (ha : 0 < a) (hd : 0 < d)
    (hsr : s ≤ r) (hvr : v ≤ r) (har : a ≤ r) (hdr : d ≤ r)
    (he : |s^2-a^2| ≤ 2*(C+1)*r^4) (hf : |v^2-d^2| ≤ 2*(C+1)*r^4) :
    |(s^2-v^2)^2/8 - (a^2-d^2)^2/8| ≤ (C+1)*r^6 := by
  have hu : |(s^2-v^2)-(a^2-d^2)| ≤ 4*(C+1)*r^4 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he, abs_le.mp hf]
  have hw : |(s^2-v^2)+(a^2-d^2)| ≤ 2*r^2 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [← sub_div, sq_sub_sq, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact (div_le_div_of_nonneg_right (mul_le_mul hw hu (abs_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

def principal (n : ℕ) := 2*π^4 / (n:ℝ)^4 * (1/25-1/169)^2

variable {n : ℕ} [NeZero n]

theorem family_degree (w : Word n) (e : Edge (pairing w)) :
    (n:ℝ) ≤ (degree (pairing w) e : ℝ) := by
  obtain ⟨b,rfl⟩ := (twoEdges w).symm.surjective e
  change (n:ℝ) ≤ (degree (pairing w) (ofBool w b) : ℝ)
  rw [degree_eq]
  cases b <;> simp <;> linarith [show (0:ℝ) ≤ n by positivity]

theorem principal_eq (w : Word n) :
    (ell (pairing w) (ofBool w true)^2 - ell (pairing w) (ofBool w false)^2)^2/8 =
    principal n := by
  rw [ell,ell,degree_eq,degree_eq,principal]
  norm_num
  ring

theorem family_gap_bound :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ {N : ℕ} [NeZero N] (w : Word N), M ≤ (N:ℝ) →
      ∀ L, Equations (pairing w) L → ∀ b : ℝ,
      |gap b (L (ofBool w true)) (L (ofBool w false)) - principal N| ≤ K / (N:ℝ)^6 := by
  obtain ⟨ρ,B,hρ,hB,h⟩ := Volume.taylor_exists
  obtain ⟨M,hM,hhi⟩ := high_valence_lengths
  obtain ⟨δ,C,hδ,hC,hh⟩ := uniform_radius Hessian.local_expansion
  refine ⟨max M (4*π / min 1 (min ρ δ)),(12*B + (C+1))*(4*π)^6,by positivity,by positivity,?_⟩
  intro N _ w hn L he b
  let r := 4*π/(N:ℝ)
  have hN : 0 < (N:ℝ) := hM.trans_le (max_le_iff.mp hn).1
  have hr : 0 < r := by unfold r; positivity
  have hlim : r ≤ min 1 (min ρ δ) := by
    rw [show r = 4*π/(N:ℝ) by rfl, div_le_iff₀ hN, mul_comm (min 1 (min ρ δ))]
    exact (div_le_iff₀ (by positivity : 0 < min 1 (min ρ δ))).mp (max_le_iff.mp hn).2
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hlim
  obtain ⟨hrρ,hrδ⟩ := le_min_iff.mp hr₂
  have hk := hhi (pairing w) (fun i => (max_le_iff.mp hn).1.trans (family_degree w i)) L he
  have ha (i) : 2 * ell (pairing w) i ≤ r := by
    rw [ell,← mul_div_assoc,show 2*(2*π) = 4*π by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (family_degree w i)
  have hal (i) : ell (pairing w) i ≤ r := by linarith [ha i,ell_pos (pairing w) i]
  have hl (i) : L i ≤ r := (hk i).trans (ha i)
  have hs (i) : |L i^2-ell (pairing w) i^2| ≤ 2*(C+1)*r^4 := by
    apply sq_error (he.1 i) (ell_pos _ i) (hl i) (hal i) hC hr₁
    have hm := hh (pairing w) L r hr hrδ he.1 hl he.2 i
    have hc := correction_bound (pairing w) (ell_pos _) hal i
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hm, abs_le.mp hc]
  let s := ofBool w true
  let v := ofBool w false
  have h₁ := leading_gap h b hr hrρ (he.1 s) (he.1 v) (hl s) (hl v)
  have h₂ := fourth_error hC hr (he.1 s) (he.1 v) (ell_pos _ s) (ell_pos _ v)
    (hl s) (hl v) (hal s) (hal v) (hs s) (hs v)
  rw [← principal_eq w, show (12*B+(C+1))*(4*π)^6 / (N:ℝ)^6 = (12*B+(C+1))*r^6 by
    unfold r; ring, abs_le]
  change -( _ ) ≤ gap b (L s) (L v) - (ell _ s^2 - ell _ v^2)^2/8 ∧
    gap b (L s) (L v) - (ell _ s^2 - ell _ v^2)^2/8 ≤ _
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂]

theorem value_at {n : ℕ} [NeZero n] (w : Word n) {L : Edge (pairing w) → ℝ}
    (h : Equations (pairing w) L) (b : ℝ) :
    objective (baseCost n b) b (2*(weight w : ℝ)) (L (ofBool w true)) (L (ofBool w false)) =
      2 * value n (weight w) b := by
  letI : Fintype (Edge (pairing w)) := Fintype.ofEquiv Bool (twoEdges w).symm
  rw [actual w b h, mul_div_cancel₀ _ two_ne_zero]
  let s := L (ofBool w true)
  let v := L (ofBool w false)
  exact ((congrArg (energy (pairing w) (cov b)) (lengths_eq w L)).symm.trans
    (energy_affine w b s v)).symm

/-- R2 Theorem 1.5, line 149. Both constants are independent of j and b. -/
theorem difference_asymptotic :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ {N : ℕ} [NeZero N], 2 ≤ N → M ≤ (N:ℝ) →
      ∀ j : ℕ, j < N → ∀ b : ℝ,
      |value N (j+1) b - value N j b -
        2*π^4 / (N:ℝ)^4 * (1/25-1/169)^2| ≤ K / (N:ℝ)^6 := by
  obtain ⟨M,K,hM,hK,h⟩ := family_gap_bound
  refine ⟨M,K,hM,hK,?_⟩
  intro N _ hn hm j hj b
  have aux (k : ℕ) (hk : k ≤ N) :
      ∃ s v, 0 < v ∧ v < s ∧ objective (baseCost N b) b (2*(k:ℝ)) s v =
        2*value N k b ∧ |gap b s v - principal N| ≤ K / (N:ℝ)^6 := by
    obtain ⟨w,rfl⟩ := weight_exists hk
    obtain ⟨L,hL,_⟩ := family_main w hn
    have he := geometry_equations _ hL
    exact ⟨_,_,he.1 _,ordered w L he,value_at w he b,h w hm L he b⟩
  obtain ⟨s,v,hv,hs,eq,hi⟩ := aux j hj.le
  obtain ⟨s',v',hv',hs',eq',hi'⟩ := aux (j+1) hj
  obtain ⟨_,_,_,_,_,hlo⟩ := attained hn hj.le b
  obtain ⟨_,_,_,_,_,hhi⟩ := attained hn (j:=j+1) hj b
  have hl := hlo s' v' hv' hs'
  have hu := hhi s v hv hs
  unfold objective at eq eq' hl hu
  push_cast at eq' hu
  change |value N (j+1) b - value N j b - principal N| ≤ _
  rw [abs_le]
  constructor
  · linarith only [hl,eq',abs_le.mp hi']
  · linarith only [hu,eq,abs_le.mp hi]

end CFMPA.Change
