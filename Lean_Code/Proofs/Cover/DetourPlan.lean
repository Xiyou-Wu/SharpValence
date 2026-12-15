import Lean_Code.Proofs.Cover.ActualFlow
import Lean_Code.Proofs.Family.ObserverHomotopy

/-! R2 §4. Fix a tower. A binary plan records all choices of detours
including those at private vertices not used by the splitting flow.
Every terminal edge is on the SAME requested sphere. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

open CFMPA.Quant.Axis Filter Set
variable {J : Type} {n : V → Spec.V4} {t : J → CFMP7.Descent.Rigidity.Tile n}

inductive Plan (W : Type) where
  | finish
  | fork (z : W) (left right : Plan W)

namespace Address
variable (a : Address w V)

def oldTiles (t : J → CFMP7.Descent.Rigidity.Tile n) (l : ℕ) : Set J :=
  {j | ∀ i, (∃ m, (t j).label i ∈ a.level m) → (t j).label i ∈ a.level l}

theorem seen (j : J) : ∀ᶠ l in atTop, j ∈ a.oldTiles t l := by
  change ∀ᶠ l in atTop, ∀ i, (∃ m, (t j).label i ∈ a.level m) → (t j).label i ∈ a.level l
  apply eventually_all.mpr
  intro i
  by_cases h : ∃ m, (t j).label i ∈ a.level m
  · obtain ⟨m,hm⟩ := h
    filter_upwards [eventually_ge_atTop m] with l hl
    exact fun _ => a.mono hl hm
  exact Eventually.of_forall fun _ f => (h f).elim

theorem late {l : ℕ} {x y : (w.stage (l+1)).V} (h : Ball.rim (w.stage (l+1)).ball x y)
    (j : J) {i k} (hc : (t j).label i = a.code (l+1) x)
    (hd : (t j).label k = a.code (l+1) y) : j ∉ a.oldTiles t l := by
  intro hj
  have H (v) : a.code (l+1) v ∈ a.level (l+1) := a.mem.mpr ⟨_,rfl⟩
  have h₁ := hj i ⟨l+1,hc.symm ▸ H _⟩
  have h₂ := hj k ⟨l+1,hd.symm ▸ H _⟩
  rw [hc] at h₁
  rw [hd] at h₂
  obtain ⟨u,hu⟩ := a.mem.mp h₁
  obtain ⟨v,hv⟩ := a.mem.mp h₂
  rw [←a.keep l u] at hu
  rw [←a.keep l v] at hv
  rw [←(a.code _).injective hu,←(a.code _).injective hv] at h
  exact (w.step l).closed _ _ h

def Marked (t : J → CFMP7.Descent.Rigidity.Tile n) :=
  ∀ m (c : (w.stage m).Cell), ∃ j, ∀ x ∈ Set.range c.val, a.code m x ∈ Set.range (t j).label

def atRim (l : ℕ) (u v : V) :=
  ∃ x y, Ball.rim (w.stage l).ball x y ∧ a.code l x = u ∧ a.code l y = v

def bend (l : ℕ) (u v z : V) :=
  z ∈ a.G l ∧ ∃ x y i, face (w.stage (l+1)).ball x y i ∧
    a.code (l+1) x = u ∧ a.code (l+1) y = v ∧ a.code (l+1) i = z

inductive Legal (a : Address w V) (m : ℕ) : ℕ → V → V → Plan V → Prop
  | finish {u v} (h : a.atRim m u v) : Legal a m m u v .finish
  | fork {l u v z r s} (h : a.atRim l u v) (e : a.bend l u v z)
      (left : Legal a m (l+1) u z r) (right : Legal a m (l+1) z v s) :
      Legal a m l u v (.fork z r s)

def Can (l : ℕ) (u v z : V) := a.bend l u v z ∧ a.atRim (l+1) u z ∧ a.atRim (l+1) z v

theorem full_lane (l) (r : Ray (w.stage l).ball) (b : Bool) (i : ℕ)
    (hi : i ≤ Lane.top (w.step l) r) :
    a.Can l (a.code l (r.endAt b)) (a.code l (r.endAt (!b)))
      (a.code (l+1) (Lane.pt (w.step l) r i)) := by
  let s := w.step l
  let z := Lane.pt s r i
  have hz : a.code (l+1) z ∈ a.G l := by
    refine mem_sdiff.mpr ⟨a.mem.mpr ⟨_,rfl⟩,?_⟩
    intro h
    obtain ⟨x,hx⟩ := a.mem.mp h
    rw [←a.keep l x] at hx
    exact s.layer.port_new (Lane.point s r hi) (s.old.mpr ⟨x,(a.code _).injective hx⟩)
  have he (c : Bool) : Ball.rim (w.stage (l+1)).ball (s.inc (r.endAt c)) z :=
    ⟨_,Lane.third s r c false hi⟩
  refine ⟨⟨hz,_,_,_,?_,a.keep l _,a.keep l _,rfl⟩,
    ⟨_,_,he _,a.keep _ _,rfl⟩,⟨_,_,SeedStar.rim_flip (he _),rfl,a.keep _ _⟩⟩
  have hf := Lane.face_at s r hi
  cases b
  · exact hf
  obtain ⟨ab,ac,bc,t,ht,hc,hz⟩ := hf
  exact ⟨ab.symm,bc,ac,t,ht,And.symm hc,hz⟩

end Address
end CFMPA.Quant.Physical.Tower
