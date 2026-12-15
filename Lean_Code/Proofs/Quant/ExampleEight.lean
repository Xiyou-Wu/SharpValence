import Lean_Code.Proofs.Quant.ExampleColor

/-! R2 L721–733. The two examples in one actual expansion, including
the empty leaf retained on both sides and the two different centers. -/
noncomputable section
namespace CFMPA.Quant.Physical.Example
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset Tower.Address
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T₀ V : Type} [Fintype T₀] {Q : Flags.Pairing T₀} {w : Tower Q}
variable (a : w.Address V) (s : Bool)

theorem one_leaf (y : root.Ticket) (hy : y.role = true) :
    a.edgeMass 1 (radial s 1) (a.arrow 1 y) = radial s 1 y := by
  letI : Fintype root.Ticket := finiteX 1
  change (∑ z : root.Ticket, if a.arrow 1 z = a.arrow 1 y then radial s 1 z else 0) = _
  rw [sum_eq_single y,if_pos rfl]
  · intro z _ hn
    rw [if_neg]
    intro e
    have hh : root.equivalent y z := a.arrow_same 1 e.symm
    rcases hh with ⟨hp,hr,hl⟩|⟨he,_⟩
    · obtain ⟨i,b,j,hj,ho⟩ := y
      obtain ⟨l,c,m,hm,hq⟩ := z
      change i = l at hp
      change b = c at hr
      change j = m at hl
      subst l c m
      exact hn rfl
    simp [hy] at he
  simp

def price (w : Tower Q) (n) (x : X n) :=
  valence (w.stage n).ball (w.r n x).c (w.r n x).d

theorem assigned (n) (x : X n) : price w n x = 5 - (style n x).last := by
  rw [← (aligned n x).1,←(w.realizes n).length x]
  have h := (w.r n x).short
  unfold Ray.last price
  omega

structure ExampleAt : Prop where
  center_prices : price w 1 (W s) = 3 ∧ price w 1 (W' s) = 3 ∧
    price w 1 (Z s) = 2 ∧ price w 1 (T s) = 2
  leaf_prices : price w 1 (endSlot s true 0) = 3 ∧ price w 1 (endSlot s true 1) = 2 ∧
    price w 1 (endSlot s true 2) = 2
  center_first : a.edgeMass 1 (radial s 1) (a.arrow 1 (W s)) = 0.047 ∧
    a.edgeMass 1 (radial s 1) (a.arrow 1 (W' s)) = 0
  leaf_first : ∀ j, a.edgeMass 1 (radial s 1) (a.arrow 1 (endSlot s true j)) =
    if j = 0 then 0 else 0.025
  junction : a.arrow 2 (plus s false) ≠ a.arrow 2 (minus s false) ∧
    a.edgeMass 2 (radial s 2) (a.arrow 2 (plus s false)) = 0.01269 ∧
    a.edgeMass 2 (radial s 2) (a.arrow 2 (minus s false)) = 0.004 ∧
    (∑ e ∈ a.represents 2 (plus s false), a.edgeMass 2 (radial s 2) e) = 0.01669
  centers : ∃ x y : (p 2).Ticket, x.parent = plus s false ∧ y.parent = minus s false ∧
    (p 2).equivalent x y ∧ (w.r 3 x).c ≠ (w.r 3 y).c
  colored : a.arrow 1 (leaf s 0) = (a.coloredApex s 0,a.terminal 2) ∧
    spokeMass 2 (radial s 2) (portion s 2) = 0.0158 ∧
    spokeMass 2 (dye s 0 true 2) (portion s 2) = 0.0056

theorem certify (h : Gap w) : ExampleAt a s := by
  refine ⟨?_,?_,actual_first a s h,?_,actual_second a s h,later_leaf a s h,
    physical_color a s,color_second a s⟩
  · obtain ⟨h₁,h₂,h₃,h₄,_⟩ := first_types s
    simp only [assigned,h₁,h₂,h₃,h₄]
    decide
  · obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := first_types s
    simp only [assigned,h₁,h₂,h₃]
    decide
  intro j
  rw [one_leaf a s _ rfl]
  obtain ⟨_,h₁,h₂,h₃⟩ := first_shares s true
  fin_cases j
  · exact h₁
  · exact h₂
  · exact h₃

theorem valence_eight {i j : (w.stage 0).V} (star : SeedStar.Single (w.stage 0).ball i j)
    (c : (w.stage 0).Cell) (h : valence (w.stage 0).ball i j = 8) :
    ∃ f, f.ang.side false = i ∧ f.ang.side true = j ∧
      f.ang.c ∈ Set.range c.val ∧ f.ang.d ∈ Set.range c.val ∧
      ∀ s, ExampleAt (a.reseed f) s := by
  obtain ⟨r,h₀,h₁⟩ := cyclic_belt (w.stage 0).ok star.axis c.val c.property (star.cover _ c.property)
  generalize valence (w.stage 0).ball i j = d at r h₀ h₁ h
  subst d
  obtain ⟨f,hg,ha,hb,hc,hd⟩ := gap_exists (w := w) star r
  exact ⟨f,ha,hb,hc.symm ▸ h₁,hd.symm ▸ h₀,fun s => certify (a.reseed f) s hg⟩

end CFMPA.Quant.Physical.Example
