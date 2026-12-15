import Lean_Code.Proofs.RadialTable
import Lean_Code.Proofs.Volume.SevenAnnulus

/-! R2 L1510–1548. The actual first split is numbered C,P₁,…,P₅,D. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant CFMPA.Annulus Finset Real Metric
open scoped Classical
variable {B α : Type} (F : Flow (Fin 7) U (Fin 4) B)

def targetMass (j : Fin 7) : ℝ := if j.val = 0 ∨ j.val = 6 then 0.05 else 0.18
theorem masses (he : F.endpt = endpt) (_ha : ∀ s, F.apex s = apex)
    (hu : F.μ = 0.028) (hp : ∀ s, F.plain s = plain) (s : Bool) :
    F.mass s = targetMass := by
  funext j
  rw [Flow.mass,hp,hu,Flow.count,he]
  unfold targetMass
  simp only [show (j.val = 0 ∨ j.val = 6) ↔ (j = 0 ∨ j = 6) by omega]
  rw [← total j]
  simp_rw [coeff_eq]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm (s := (univ : Finset U)),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset U)),mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases e : endpt i k = j <;> simp [e]

def targetAngle (j : Fin 7) : ℝ := if j.val = 0 ∨ j.val = 6 then 1 else 0
def multiplicity : Fin 7 → ℝ := ![0,1,2,2,2,1,0]

theorem four_counts (he : F.endpt = endpt) :
    F.count = multiplicity := by
  ext j
  simp only [Flow.count,he,Fin.sum_univ_succ,Fintype.sum_bool]
  fin_cases j <;> norm_num [endpt,multiplicity,Fin.ext_iff]

theorem seven_rates (he : F.endpt = endpt) (hm : F.mass true = targetMass)
    (hu : F.μ = 0.028) :
    F.rate 0.003306 = ![0.10,0.366612,0.373224,0.373224,0.373224,0.366612,0.10] ∧
    (fun j => 0.68*targetAngle j - F.gain (1/2) j) =
      ![0.68,-0.028,-0.056,-0.056,-0.056,-0.028,0.68] := by
  constructor <;> ext j <;> fin_cases j <;>
    norm_num [Flow.rate,Flow.gain,hm,hu,four_counts F he,multiplicity,targetMass,targetAngle]

theorem seven_terminals (he : F.endpt = endpt) (hm : F.mass true = targetMass)
    (hu : F.μ = 0.028) :
    (∑ j, G (F.rate 0.003306 j) (0.68*targetAngle j - F.gain (1/2) j)) =
      2*G 0.1 0.68 + 2*G 0.366612 (-0.028) + 3*G 0.373224 (-0.056) := by
  obtain ⟨h1,h2⟩ := seven_rates F he hm hu
  simp_rw [h1,show ∀ j, 0.68*targetAngle j-F.gain (1/2) j = _ from fun j => congrFun h2 j]
  simp [Fin.sum_univ_succ]
  ring

theorem seven_annulus {L Ω : ℝ}
    (grp : F.Grouped 0.060 (0.46*0.060) Rstar Mstar)
    (he : F.endpt = endpt) (hm : ∀ s, F.mass s = targetMass) (hu : F.μ = 0.028)
    (Z : Fin 7 ⊕ α ⊕ B → ℂ) (r : Fin 7 ⊕ α ⊕ B → ℝ)
    (hL : 0 < L) (hr : ∀ i, 0 < r i)
    (band : ∀ i, 1 ≤ ‖Z i‖-r i ∧ ‖Z i‖+r i ≤ exp L)
    (dis : ∀ i j, i ≠ j → Disjoint (ball (Z i) (r i)) (ball (Z j) (r j)))
    (b : α → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hA : ∀ s : Finset α, ∑ i ∈ s, b i ^ 2 ≤ Astar) :
    let h := fun j => halfWidth Z r (.inl j)
    let T := fun j => tau (Z (.inl j)) (r (.inl j))
    let z := fun j => Z (.inl j)
    let c := fun i => halfWidth Z r (.inr (.inl i))
    let d := fun v => halfWidth Z r (.inr (.inr v))
    let t := fun v => tau (Z (.inr (.inr v))) (r (.inr (.inr v)))
    let a := fun v => Z (.inr (.inr v))
    |Ω| ≤ (spread (h 0)+spread (h 6)) + 2 * (∑' i, b i * spread (c i)) →
    (∀ s u j, 0 < F.plain s u j ∨ (∃ i k, F.apex s i = u ∧ F.endpt i k = j) →
      let v := F.loc s u
      Flow.along L s (t v) ≤ d v + 2*(∑' w, F.incoming s u w*d w) ∧
      cylinder (T j) (z j) (t v) (a v) ≤ d v+h j+2*(∑' w, F.outgoing s u j w*d w)) →
    |Ω| < 21331/6800 ∧ (21331:ℝ)/6800 < π := by
  intro h T z c d t a ang moves
  have hc : ∀ j, F.rate 0.003306 j < 1 := by
    rw [(seven_rates F he (hm true) hu).1]
    intro j
    fin_cases j <;> norm_num
  have hn : ∀ i, F.endpt i true ≠ F.endpt i false := by
    rw [he]
    decide
  have h1 : ∑ j, F.mass true j = 1 := by
    rw [hm]
    norm_num [targetMass,Fin.sum_univ_succ]
  have h2 : (∑ j, targetAngle j * spread (h j)) = (spread (h 0)+spread (h 6)) := by
    norm_num [targetAngle,Fin.sum_univ_succ]; rfl
  rw [← h2] at ang
  obtain ⟨hd,hx,hk,_⟩ := parameters
  have H := annulus F (q:=0.68) (γ:=1/2) (δ:=0.003306) (ξ:=0.126612)
    (by norm_num) (by norm_num) (by rw [hu]; exact hd) (by norm_num [max_def])
    (by norm_num) hk grp ((hm true).trans (hm false).symm) h1 hc hn
    Z r hL hr band dis targetAngle b hb hA ang moves
  rw [seven_terminals F he (hm true) hu,Fintype.card_fin,Nat.cast_ofNat] at H
  exact turn_of_annulus (by unfold Δ; linarith only [H])

end CFMPA.Radial
