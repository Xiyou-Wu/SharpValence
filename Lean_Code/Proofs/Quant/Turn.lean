import Lean_Code.Proofs.Quant.Split
import Lean_Code.Proofs.Quant.Conjugate
import Lean_Code.Proofs.Quant.Groups
import Lean_Code.Foundations.Annulus.PlanePacking

/-! R2 §6. The estimate for countably or arbitrarily indexed pairwise disjoint
disks follows from the projected displacement inequalities and mass bounds.
Indices 0,1 of the ring mean C,D, indices 2,...,6 mean P₁,...,P₅. -/
namespace CFMPA.Quant
open Real Finset Metric
noncomputable section

def Δ : ℝ := (2*0.060+2*0.003306)^2-4*0.060^2
def radialBudget : ℝ := 8*Rstar + 8*Δ + 2*(1/2)^2*Mstar

theorem parameters :
    (0.028:ℝ)*(√(1+(1/2)^2)-1) ≤ 0.003306 ∧
    max (2*0.060+2*0.003306 : ℝ) (2*(1+1/2)*0.46*0.060) = 0.126612 ∧
    (1:ℝ)+0.126612^2/(6*(1-0.126612^2)) ≤ 1.003 ∧
    (2:ℝ)*0.68^2*Astar < 0.6031 ∧ 1.003/2*radialBudget < 0.6882 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1+(1/2)^2)]
  all_goals norm_num [max_def,radialBudget,Δ,Astar,Rstar,Mstar]

theorem turn_of_annulus {Ω : ℝ}
    (hp : 0.68*|Ω| ≤ 2*0.68^2*Astar + 1.003*(4*Rstar+(1/2)^2*Mstar+4*Δ) +
      2*G 0.1 0.68 + 2*G 0.366612 (-0.028) + 3*G 0.373224 (-0.056)) :
    |Ω| < 21331/6800 ∧ (21331:ℝ)/6800 < π := by
  obtain ⟨h1,h2,h3⟩ := G_bounds
  obtain ⟨_,_,_,ha,hr⟩ := parameters
  unfold radialBudget at hr
  constructor <;> linarith only [h1,h2,h3,hp,ha,hr,pi_gt_d6]

def terminalRad (h : Fin 7 → ℝ) :=
  0.1*(h 0+h 1) + 0.366612*(h 2+h 6) + 0.373224*(h 3+h 4+h 5)
def terminalGain (h : Fin 7 → ℝ) :=
  0.028*(spread (h 2)+spread (h 6)) +
  0.056*(spread (h 3)+spread (h 4)+spread (h 5))
def terminalAngle (h : Fin 7 → ℝ) := spread (h 0)+spread (h 1)

theorem terminals {h : Fin 7 → ℝ} (hh : ∀ i, 0 ≤ h i) :
    terminalRad h - terminalGain h + 0.68 * terminalAngle h -
      ∑ i, charge (h i) ≤ 2*0.2848 + 2*0.0587 + 3*0.0516 := by
  have he (i) := endpoint_bound (hh i)
  have hf (i) := flank_bound (hh i)
  have hm (i) := middle_bound (hh i)
  unfold benefit at he hf hm
  simp only [terminalRad,terminalGain,terminalAngle,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,charge,spread]
  linarith! only [he 0,he 1,hf 2,hf 6,hm 3,hm 4,hm 5]

variable {α β : Type}

theorem finite_charges {s : Finset α} {t : Finset β} {H : ℝ}
    {a b : α → ℝ} {d w : β → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.13)
    (hb : ∑ i ∈ s, (b i)^2 ≤ Astar)
    (hr : ∑ j ∈ t, (w j)^2 ≤ radialBudget)
    (hp : (∑ i ∈ s, charge (a i)) + (∑ j ∈ t, charge (d j)) ≤ H) :
    2*0.68*(∑ i ∈ s, b i*spread (a i)) + (∑ j ∈ t, w j*d j) ≤
      H + 2*0.68^2*Astar + 1.003/2*radialBudget := by
  have ha' := sum_le_sum (s := s) fun i _ => angular_charge (ha i) 0.68 (b i)
  have hr' := sum_le_sum (s := t) fun j _ => radial_charge (hw j).1 (hw j).2 (d j)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at ha'
  rw [sum_sub_distrib, ← mul_sum] at hr'
  linarith only [hp,ha',hr',hb,hr]

theorem spread_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ spread h := by
  rw [spread,arctan_nonneg,sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)

theorem charges {H : ℝ} {a b : α → ℝ} {d w : β → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ j, 0 ≤ d j)
    (hb0 : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.13)
    (hb : ∀ s : Finset α, ∑ i ∈ s, (b i)^2 ≤ Astar)
    (hr : ∀ t : Finset β, ∑ j ∈ t, (w j)^2 ≤ radialBudget)
    (hp : ∀ (s : Finset α) (t : Finset β),
      (∑ i ∈ s, charge (a i)) + (∑ j ∈ t, charge (d j)) ≤ H) :
    2*0.68*(∑' i, b i*spread (a i)) + (∑' j, w j*d j) ≤
      H + 2*0.68^2*Astar + 1.003/2*radialBudget := by
  rw [← tsum_mul_left,← le_sub_iff_add_le]
  apply Real.tsum_le_of_sum_le
  · intro i
    exact mul_nonneg (by norm_num) (mul_nonneg (hb0 i) (spread_nonneg (ha i)))
  intro s
  rw [← mul_sum,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  apply Real.tsum_le_of_sum_le
  · intro j
    exact mul_nonneg (hw j).1 (hd j)
  intro t
  rw [le_sub_iff_add_le,add_comm]
  exact finite_charges ha hw (hb s) (hr t) (hp s t)

theorem turn_of_projection {L Ω : ℝ} {h : Fin 7 → ℝ}
    {a b : α → ℝ} {d w : β → ℝ}
    (hh : ∀ i, 0 ≤ h i) (ha : ∀ i, 0 ≤ a i) (hd : ∀ j, 0 ≤ d j)
    (hb0 : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.13)
    (hb : ∀ s : Finset α, ∑ i ∈ s, (b i)^2 ≤ Astar)
    (hr : ∀ t : Finset β, ∑ j ∈ t, (w j)^2 ≤ radialBudget)
    (hp : ∀ (s : Finset α) (t : Finset β),
      (∑ i ∈ s, charge (a i)) + (∑ j ∈ t, charge (d j)) ≤ L - ∑ i, charge (h i))
    (ang : |Ω| ≤ terminalAngle h + 2*(∑' i, b i*spread (a i)))
    (rad : L + terminalGain h ≤ terminalRad h + (∑' j, w j*d j)) :
    |Ω| < 21331/6800 ∧ (21331:ℝ)/6800 < π := by
  obtain ⟨_,_,_,ha',hr'⟩ := parameters
  constructor
  · linarith only [charges ha hd hb0 hw hb hr hp,terminals hh,ang,rad,ha',hr']
  · linarith only [pi_gt_d6]

abbrev Collection (α β : Type) := Fin 7 ⊕ α ⊕ β

def halfWidth {ι : Type} (z : ι → ℂ) (r : ι → ℝ) (i : ι) :=
  CFMP7.Annulus.width ‖z i‖ (r i)/2

theorem turn_of_disks {L Ω : ℝ} {z : Collection α β → ℂ} {r : Collection α β → ℝ}
    (hl : 0 < L) (hr0 : ∀ i, 0 < r i)
    (hband : ∀ i, 1 ≤ ‖z i‖-r i ∧ ‖z i‖+r i ≤ exp L)
    (hdisj : ∀ i j, i ≠ j → Disjoint (ball (z i) (r i)) (ball (z j) (r j)))
    {b : α → ℝ} {w : β → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 0.13)
    (hb : ∀ s : Finset α, ∑ i ∈ s, (b i)^2 ≤ Astar)
    (hr : ∀ t : Finset β, ∑ j ∈ t, (w j)^2 ≤ radialBudget) :
    let h := fun i => halfWidth z r (.inl i)
    let a := fun i => halfWidth z r (.inr (.inl i))
    let d := fun j => halfWidth z r (.inr (.inr j))
    |Ω| ≤ terminalAngle h + 2*(∑' i, b i*spread (a i)) →
    L + terminalGain h ≤ terminalRad h + (∑' j, w j*d j) →
    |Ω| < 21331/6800 ∧ (21331:ℝ)/6800 < π := by
  intro h a d ang rad
  have hs (i) : r i < ‖z i‖ := by linarith [(hband i).1]
  have hwid (i) : 0 ≤ halfWidth z r i :=
    div_nonneg (CFMP7.Annulus.width_nonneg (hr0 i).le (hs i)) (by norm_num)
  refine turn_of_projection (fun i => hwid (.inl i)) (fun i => hwid (.inr (.inl i)))
    (fun j => hwid (.inr (.inr j))) hb0 hw hb hr ?_ ang rad
  intro s t
  let S := (univ : Finset (Fin 7)).disjSum (s.disjSum t)
  have hpack := CFMP7.Annulus.plane_packing (S := S) hl (fun i _ => hr0 i)
    (fun i _ => hband i) (fun i _ j _ => hdisj i j)
  have hp := CFMP7.Annulus.total_of_disk_integrals (S := S)
    (fun i _ => ⟨(hr0 i).le,hs i⟩) (fun i _ => rfl) hpack
  unfold S at hp
  rw [sum_disjSum,sum_disjSum] at hp
  rw [le_sub_iff_add_le,add_comm]
  exact hp

end
end CFMPA.Quant
