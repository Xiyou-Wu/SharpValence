import Lean_Code.Proofs.Quant.Track

/-! Initial branch and seven marked spokes on either side. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball
variable {V : Type} {D : Ball.Complex V}

/-- The outer side of XC and XD is omitted. -/
def Omit (i : Fin 7) (b : Bool) : Prop := (i = 0 ∧ b = false) ∨ (i = 6 ∧ b = true)

structure Begin (D : Ball.Complex V) where
  ang : Ray D
  radial : Bool → Fin 7 → Ray D
  ang_price : valence D ang.c ang.d = 1
  rad_price : ∀ b i, valence D (radial b i).c (radial b i).d = 2
  center : ∀ b i, (radial b i).c = ang.side b
  first : ∀ b, (radial b 0).d = ang.c
  last : ∀ b, (radial b 6).d = ang.d
  matched : ∀ i, (radial false i).d = (radial true i).d
  distinct : ∀ b i c j, (radial b i).edge = (radial c j).edge → b = c ∧ i = j
  apart : ∀ b i, (radial b i).edge ≠ ang.edge
  mixed : ∀ b i u v, (radial b i).tri u = ang.tri v → Omit i u ∧ b = v
  common : ∀ b i c j u v, i ≠ j ∨ b ≠ c →
    (radial b i).tri u = (radial c j).tri v →
    b = c ∧ ((i.val+1 = j.val ∧ u = true ∧ v = false) ∨
      (j.val+1 = i.val ∧ u = false ∧ v = true) ∨ (Omit i u ∧ Omit j v))
  colored : ∀ b (i : Fin 4),
    (radial b ⟨i.val+1,by omega⟩).tri true =
      (radial b ⟨i.val+2,by omega⟩).tri false

end CFMPA.Quant.Physical
