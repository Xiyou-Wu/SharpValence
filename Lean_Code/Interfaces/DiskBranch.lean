import Lean_Code.Interfaces.DiskRoutes

/-! R2 Lemma displace. Recover the exact real turn of the completed
path from its four marked wall labels, before using any angle bound. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Axis CFMPA.Radial CFMP7.Winding
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V J : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} (A : w.Address V)
  {n : V → V4} {t : J → Tile n} {j : J} {σ : Equiv.Perm Idx}

structure Aligned (A : w.Address V) (t : J → Tile n) (j : J) (σ : Equiv.Perm Idx) : Prop where
  a : (t j).label (σ 0) = A.pole true
  b : (t j).label (σ 1) = A.pole false
  c : (t j).label (σ 2) = A.terminal 0
  d : (t j).label (σ 3) = A.terminal 6

theorem poles (hn : WallNormals n) (h : A.Aligned t j σ) :
    Nonempty (Poles n (A.pole true) (A.pole false)) := by
  rw [← h.a,← h.b]
  apply poles_exist hn ((t j).inj.ne (σ.injective.ne (by decide)))
  rw [Tile.product]
  exact edge_gt_one _ (σ.injective.ne (by decide))

theorem face (h : A.Aligned t j σ) :
    FaceAt t (A.pole true) (A.pole false) (A.terminal 0) (A.terminal 6) (A.terminal 6) := by
  rw [← h.a,← h.b,← h.c,← h.d]
  exact initial_face _ _ _

theorem tiled (hn : WallNormals n) (ha : ∀ j, Ordinary (t j).A)
    (sep : SeparateTiles t) (ac : Across t ha)
    (lf : LocallyFinite (fun j => Set.range ((t j).point hn))) (h : A.Aligned t j σ) :
    Tiled t (A.pole true) (A.pole false) := by
  rw [← h.a,← h.b]
  exact ⟨hn,ha,sep,ac,lf,(t j).inj.ne (σ.injective.ne (by decide)),j,⟨_,rfl⟩,⟨_,rfl⟩⟩

abbrev Completion (p : Poles n (A.pole true) (A.pole false)) :=
  Path (p.z (A.terminal 0)) (p.z (A.terminal 6))

theorem path (p : Poles n (A.pole true) (A.pole false))
    (g : Tiled t (A.pole true) (A.pole false)) (h : A.Aligned t j σ) :
    ∃ γ : A.Completion p, p.Walk t (A.terminal 0) (A.terminal 6) γ :=
  p.projected g (A.face h) (A.term_inj.ne (by decide))

theorem branch (p : Poles n (A.pole true) (A.pole false))
    (g : Tiled t (A.pole true) (A.pole false)) (h : A.Aligned t j σ)
    (γ : A.Completion p) (hγ : p.Walk t (A.terminal 0) (A.terminal 6) γ) :
    Sharp.cornerTurn (t j) σ (variation γ) ∧
    variation γ = (A.spokePoint p 6 / A.spokePoint p 0).arg ∧
    |variation γ| = Frame.Edge.width (t j).A σ ∧
    variation γ = if 0 < Sharp.tileDet (t j) σ then -|variation γ| else |variation γ| := by
  obtain ⟨hn,he,hπ⟩ := p.complete g (A.face h) hγ
  have hc : Sharp.cornerTurn (t j) σ (variation γ) := by
    rw [Sharp.cornerTurn,h.a,h.b,h.c,h.d]
    exact Sharp.branch_of_path p.det p.iso p.aligned p.time γ.continuous hn
      (p.radius_pos g.hn _) (p.radius_pos g.hn _) γ.source γ.target
  exact ⟨hc,he,Sharp.tile_signed hc hπ⟩

theorem heights (p : Poles n (A.pole true) (A.pole false)) (h : A.Aligned t j σ) :
    Real.cosh p.H = Frame.slots (t j).A (Glue.index (σ 0) (σ 1)) := by
  rw [p.height.2.2,←h.a,←h.b,Tile.product]
  exact read_pair _ _ _ (σ.injective.ne (by decide))

end CFMPA.Quant.Physical.Tower.Address
