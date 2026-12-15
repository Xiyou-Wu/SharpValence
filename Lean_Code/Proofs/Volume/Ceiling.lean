import Lean_Code.Proofs.Volume.Displacement
import Lean_Code.Proofs.Quant.Turn

/-! R2 1580–1645. Exact entries of the polynomial and ceiling tables,
including the three-unit allowance at the maximum. -/
noncomputable section
namespace CFMPA.Annulus.HalfAngle
open Real Set CFMPA.Quant CFMP7.Annulus

def pMax (a b : ℝ) := max (-2) (-2+2*(a-b))

theorem p_max (a b : ℝ) :
    IsGreatest ((deriv (p a b)) '' Icc 0 1) (pMax a b) := by
  refine ⟨?_,?_⟩
  · rcases le_total a b with h|h
    · exact ⟨0,left_mem_Icc.mpr zero_le_one,by
        rw [(p_deriv a b 0).deriv,pMax,max_eq_left (by linarith)]; ring⟩
    exact ⟨1,right_mem_Icc.mpr zero_le_one,by
      rw [(p_deriv a b 1).deriv,pMax,max_eq_right (by linarith)]; ring⟩
  rintro _ ⟨t,⟨h0,h1⟩,rfl⟩
  rw [(p_deriv a b t).deriv,pMax]
  rcases le_total a b with h|h
  · exact le_max_of_le_left (by nlinarith)
  exact le_max_of_le_right (by nlinarith)

def sample (a b t : ℝ) := (p a b 0,p a b 1,pMax a b,p a b t)

theorem sample_table :
    sample 0.10 0.68 0.354 = (0.78,-1.8,-2,-0.00068328) ∧
    sample 0.366612 (-0.028) 0.175 = (0.338612,-1.266776,-1.210776,0.0006969925) ∧
    sample 0.373224 (-0.056) 0.164 = (0.317224,-1.253552,-1.141552,0.000768408704) := by
  norm_num [sample,p,pMax,max_def]

def rounded (a b t : ℝ) : ℤ × ℤ × ℤ × ℤ :=
  (⌈10^6 * Q₁ a b t⌉,⌈10^6 * Q₂ a b t⌉,⌈10^6 * Q₃ t⌉,⌈10^6 * Q₄ a b t⌉)

set_option maxHeartbeats 800000 in
theorem ceiling_table :
    rounded 0.10 0.68 0.354 = (553975,-17268,-251943,18) ∧
    rounded 0.366612 (-0.028) 0.175 = (118537,1411,-61269,1) ∧
    rounded 0.373224 (-0.056) 0.164 = (104065,1263,-53804,1) := by
  simp only [rounded,Prod.mk.injEq,Int.ceil_eq_iff]
  norm_num [Q₁,Q₂,Q₃,Q₄]

theorem ceil_bound {a b x : ℝ} {u v w y : ℤ}
    (h : rounded a b x = (u,v,w,y)) (ha : a ∈ Ico 0 1) (hb : 0 < a+b) (hab : a-b ≤ 1/2)
    (hx : x ∈ Icc 0 0.359) (hg : |p a b x| < 0.001) :
    10^6 * G a b < (u:ℝ)+v+w+y+3 := by
  simp only [rounded,Prod.mk.injEq,Int.ceil_eq_iff] at h
  obtain ⟨⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩,_,h4⟩ := h
  have hm := (displacement ha.2 hb hab hx hg).2
  have hn := four ha.1 b (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  linarith only [hm,hn,h1,h2,h3,h4]

theorem tight_bounds :
    10^6 * G 0.10 0.68 < 284785 ∧ 10^6 * G 0.366612 (-0.028) < 58683 ∧
    10^6 * G 0.373224 (-0.056) < 51528 := by
  obtain ⟨h1,h2,h3⟩ := ceiling_table
  refine ⟨?_,?_,?_⟩
  · convert ceil_bound h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [p]) using 1
    norm_num
  · convert ceil_bound h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [p]) using 1
    norm_num
  convert ceil_bound h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [p]) using 1
  norm_num

theorem pi_bound :
    π = 4*(arctan (1/2)+arctan (1/3)) ∧
    4*(oddSum (-1) (1/2) 4 + oddSum (-1) (1/3) 4) = 1538665/489888 ∧
    3.14 < (1538665:ℝ)/489888 ∧ (1538665:ℝ)/489888 < π := by
  have he : π = 4*(arctan (1/2)+arctan (1/3)) := by
    rw [arctan_add (by norm_num)]
    norm_num [arctan_one]
    ring
  refine ⟨he,by norm_num [oddSum],by norm_num,?_⟩
  rw [he]
  have h := atan_below (show (0:ℝ) ≤ 1/2 by norm_num) 6 (by decide)
  have g := atan_below (show (0:ℝ) ≤ 1/3 by norm_num) 4 (by decide)
  norm_num [oddSum] at h g
  linarith

theorem total {Ω : ℝ}
    (hp : 0.68*|Ω| ≤ 2*0.68^2*Astar + 1.003*(4*Rstar+(1/2)^2*Mstar+4*Δ) +
      2*G 0.1 0.68 + 2*G 0.366612 (-0.028) + 3*G 0.373224 (-0.056)) :
    0.68*|Ω| < 2.1331 ∧ |Ω| < 21331/6800 ∧ (21331:ℝ)/6800 < π := by
  obtain ⟨h1,h2,h3⟩ := tight_bounds
  rw [show (0.10:ℝ) = 0.1 by norm_num] at h1
  obtain ⟨_,_,_,ha,hr⟩ := parameters
  obtain ⟨_,_,hu,hp'⟩ := pi_bound
  unfold radialBudget at hr
  have H : 0.68*|Ω| < 2.1331 := by linarith only [h1,h2,h3,hp,ha,hr]
  exact ⟨H,by linarith only [H],by linarith only [hu,hp']⟩

end CFMPA.Annulus.HalfAngle

