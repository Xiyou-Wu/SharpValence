import Lean_Code.Proofs.Quant.ExampleGap

/-! R2 L733. A colored portion of the U₁–P₂ or V₁–P₂ ticket
contributes to the common virtual apex of 158 units. -/
noncomputable section
namespace CFMPA.Quant.Physical.Example
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset Tower.Address
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T₀ V : Type} [Fintype T₀] {Q : Flags.Pairing T₀} {w : Tower Q}
variable (a : w.Address V) (s : Bool)

def leaf (j : Fin 4) : root.Ticket :=
  ⟨some (s,2),true,j.val,Nat.lt_succ_iff.mp j.isLt,by
    rintro u _ ⟨_,h,_⟩;simp [Omit,Fin.ext_iff] at h⟩

def portion (i : Fin 3) : (p 1).Ticket :=
  ⟨leaf s 0,false,i.val,Nat.lt_succ_iff.mp i.isLt,by
    rintro u _ ⟨_,_,⟨h,_⟩,_⟩;simp [Omit,Fin.ext_iff] at h⟩

def mate : (p 1).Ticket :=
  ⟨leaf s 1,false,0,Nat.zero_le _,by
    rintro u _ ⟨_,_,⟨h,_⟩,_⟩;simp [Omit,Fin.ext_iff] at h⟩

theorem physical_color :
    a.arrow 1 (leaf s 0) = (a.coloredApex s 0,a.terminal 2) := by
  obtain ⟨x,he,_,hh⟩ := a.issue s 0 true
  have hp : dye s 0 true 1 (leaf s 0) = 0.028 := by
    change dyeStart s 0 true (leaf s 0) = _
    exact if_pos ⟨rfl,rfl,rfl⟩
  rw [hh] at hp
  split at hp
  next e =>
    rw [←e]
    exact he
  norm_num at hp

theorem color_first :
    radial s 1 (leaf s 0) = 0.031 ∧ radial s 1 (leaf s 1) = 0.060 ∧
    dye s 0 true 1 (leaf s 0) = 0.028 ∧ dye s 0 true 1 (leaf s 1) = 0 := by
  have hh (i : Fin 4) := CFMPA.Radial.mass_at (x := leaf s i) (s := s) (j := 2) rfl
  simp only [CFMPA.Radial.side] at hh
  refine ⟨?_,?_,if_pos ⟨rfl,rfl,rfl⟩,?_⟩
  · rw [radial,hh]
    norm_num [CFMPA.Radial.entry,Style.value,leaf]
  · rw [radial,hh]
    norm_num [CFMPA.Radial.entry,Style.value,leaf]
  change dyeStart _ _ _ _ = _
  exact if_neg (fun h => (show (1:ℕ) ≠ 0 by decide) h.2.2)

theorem color_types : style 1 (leaf s 0) = Style.outside false ∧
    style 1 (leaf s 1) = Style.middle false := by
  change (Style.radial 2).spawn true 0 = _ ∧ (Style.radial 2).spawn true 1 = _
  norm_num [Style.spawn,Style.last,Style.mark,Omit,Style.openEnd,Fin.ext_iff]

theorem color_rates : share 1 (portion s 0) = 0.37 ∧ share 1 (portion s 1) = 0.43 ∧
    share 1 (portion s 2) = 0.20 ∧ share 1 (mate s) = 0.16 := by
  change (style 1 (leaf s 0)).rate 0 = _ ∧ (style 1 (leaf s 0)).rate 1 = _ ∧
    (style 1 (leaf s 0)).rate 2 = _ ∧ (style 1 (leaf s 1)).rate 0 = _
  rw [(color_types s).1,(color_types s).2]
  norm_num [Style.rate,Style.value,shares]

theorem color_pair : (p 1).equivalent (portion s 2) (mate s) :=
  .inr ⟨rfl,rfl,true,false,rfl,rfl,rfl,rfl,rfl,leaf s 0,leaf s 1,
    root.equivalent_refl _,root.equivalent_refl _,⟨rfl,rfl⟩,rfl,rfl⟩

theorem combined {f : a.flow.Mass} {k} (h : a.flow.Good f k) (hk : k ≤ 1) :
    spokeMass 2 (f 2) (portion s 2) =
      f 1 (leaf s 0) * 0.20 + f 1 (leaf s 1) * 0.16 := by
  rw [a.merger h hk _ _ (color_pair s) (show (2:ℕ) ≠ 0 by decide)]
  rw [(color_rates s).2.2.1,(color_rates s).2.2.2]
  change spokeMass 1 (f 1) (leaf s 0) * _ + spokeMass 1 (f 1) (leaf s 1) * _ = _
  rw [initial_single _ (.inl rfl),initial_single _ (.inl rfl)]

include a in
theorem color_second :
    spokeMass 2 (radial s 2) (portion s 2) = 0.0158 ∧
    spokeMass 2 (dye s 0 true 2) (portion s 2) = 0.0056 := by
  have m := combined a s (f := radial s) (a.good _) (by decide)
  have c := combined a s (a.good_dye s 0 true) (by decide)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := color_first s
  rw [m,c,h₁,h₂,h₃,h₄]
  norm_num

end CFMPA.Quant.Physical.Example
