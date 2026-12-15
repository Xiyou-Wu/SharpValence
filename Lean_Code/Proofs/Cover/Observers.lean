import Lean_Code.Proofs.Cover.ActualPath
import Lean_Code.Interfaces.TowerStart

/-! R2 §4. In a developed component, arbitrary plans, late depths
and observers give homotopic punctured-plane projections. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

open CFMPA.Quant.Axis CFMP7.Spec CFMP7.Descent.Rigidity CFMP7.Winding Filter Set
open scoped unitInterval
variable {J : Type} {n : V → V4} {t : J → Tile n} {A B : V}
namespace Address
variable (a : Address w V)

variable {a} (p : Poles n A B) {o o' : H} {u v : V}

theorem independent (g : Tiled t A B) (ho : p.Inside o) (ho' : p.Inside o')
    (mark : a.Marked t) (ha : A ∈ a.level 0) (hb : B ∈ a.level 0)
    (h : a.atRim 0 u v) (hu : Off A B u) (hv : Off A B v)
    {C : Set H} (hc : IsCompact C) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      ∀ r, a.Legal (m+1) 0 u v r → ∀ s, a.Legal (l+1) 0 u v s →
      (∃ γ : Path (p.z u) (p.z v), Draw p univ o r u v γ) ∧
      (∃ η : Path (p.z u) (p.z v), Draw p univ o' s u v η) ∧
      ∀ γ η : Path (p.z u) (p.z v), Draw p univ o r u v γ → Draw p univ o' s u v η →
        Draw p Cᶜ o r u v γ ∧ Draw p Cᶜ o' s u v η ∧
        variation γ = variation η ∧ variation γ = (p.z v / p.z u).arg ∧
        ∃ F : I × I → ℂ, Continuous F ∧ (∀ i, F i ≠ 0) ∧ (∀ i, F (0,i) = γ i) ∧
          (∀ i, F (1,i) = η i) ∧ (∀ i, F (i,0) = p.z u) ∧ (∀ i, F (i,1) = p.z v) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((paths p g ho mark ha hb h hu hv hc).and (paths p g ho' mark ha hb h hu hv hc))
  refine ⟨N,fun m hm l hl r hr s hs => ?_⟩
  obtain ⟨f,all⟩ := (hN m hm).1.2 r hr
  obtain ⟨f',all'⟩ := (hN l hl).2.2 s hs
  refine ⟨f,f',fun γ η hγ hη => ?_⟩
  obtain ⟨a,b,c,_⟩ := all γ hγ
  obtain ⟨d,e,f,_⟩ := all' η hη
  exact ⟨a,d,c.trans f.symm,c,Poles.punctured b e (c.trans f.symm)⟩

end Address

open CFMP7.Realization CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
variable {P : Realization.Pairing T} (sev : Seven P) (r : Relabel P (Glue.pairing Q))
    {m : ↥(Labels r w.componentRoot) → V4} {tiles : Members Q w.componentRoot → Tile m}

theorem marked (labels : ∀ j, (tiles j).label = label r j) :
    (w.address sev r).Marked tiles := by
  intro l c
  refine ⟨w.chamber sev r l c,fun x hx => ?_⟩
  rw [labels]
  exact w.read_label sev r l c x hx

theorem actual_paths (labels : ∀ j, (tiles j).label = label r j) :
    let a := w.address sev r
    let A := a.code 0 (w.start.ang.side true)
    let B := a.code 0 (w.start.ang.side false)
    let u := a.code 0 w.start.ang.c
    let v := a.code 0 w.start.ang.d
    Tiled tiles A B → ∀ (p : Poles m A B) (x : H), x ∈ interior (wallRegion m) →
      ∃ o : H, o.val = p.M.mulVec x.val ∧ p.Inside o ∧
      ∀ C : Set H, IsCompact C →
      ∀ᶠ l in atTop, (∃ q, a.Legal (l+1) 0 u v q) ∧
      ∀ q, a.Legal (l+1) 0 u v q →
        (∃ γ : Path (p.z u) (p.z v), Address.Draw p univ o q u v γ) ∧
        ∀ γ : Path (p.z u) (p.z v), Address.Draw p univ o q u v γ →
          Address.Draw p Cᶜ o q u v γ ∧ (∀ i, γ i ≠ 0) ∧ variation γ = (p.z v/p.z u).arg ∧
          |variation γ| < Real.pi := by
  intro a A B u v g p x hx
  obtain ⟨o,he,ho⟩ := Poles.inside_coordinates g p x hx
  refine ⟨o,he,ho,fun _ hc => Address.paths p g ho (marked sev r labels)
    (a.mem.mpr ⟨_,rfl⟩) (a.mem.mpr ⟨_,rfl⟩)
    ⟨_,_,⟨_,w.start.ang.faces true⟩,rfl,rfl⟩ ?_ ?_ hc⟩
  · exact ⟨(a.code _).injective.ne (w.start.ang.faces true).1.2.1,
      (a.code _).injective.ne (w.start.ang.faces false).1.2.1⟩
  exact ⟨(a.code _).injective.ne (w.start.ang.faces true).1.2.2.1,
    (a.code _).injective.ne (w.start.ang.faces false).1.2.2.1⟩

end CFMPA.Quant.Physical.Tower
