import Lean_Code.Proofs.Cover.Draw

/-! R2 §4. The location of every trimmed edge follows from its
coordinates. No avoidance condition is imposed on the input drawing. -/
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

variable {a} (p : Poles n A B) {o : H} {O : Set H} {m l : ℕ} {u v : V} {r : Plan V}

theorem trim_outer (g : Tiled t A B) (mark : a.Marked t)
    (h : a.atRim (m+1) u v) {e : I → H} (he : p.Trim O u v e) :
    p.Trim (p.outer t g.hn (a.oldTiles t m)) u v e := by
  obtain ⟨j,hj,i,k,_,rfl,rfl⟩ := h.tile mark
  refine ⟨he.cont,fun s => ?_,he.chamber,he.segment,he.left,he.right⟩
  let b := p.aligned_tile (t j)
  have ha : Realization.Ordinary b.A := g.ha j
  refine ⟨j,hj,(b.mem_range ha (p.aligned_hn g.hn) (he.chamber s)).mpr ?_⟩
  intro l
  obtain ⟨x,y,hx,hy,_,eq⟩ := he.segment s
  change (e s).val = x • p.vec (b.label i) + y • p.vec (b.label k) at eq
  rw [eq,map_add,map_smul,map_smul,b.coord_col ha i,b.coord_col ha k]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp <;> positivity

theorem Draw.restrict {x y : ℂ} {γ : Path x y} (h : Draw p O o r u v γ)
    {O' : Set H} (hsub : O ⊆ O') : Draw p O' o r u v γ := by
  induction h with
  | finish he hl hm hr =>
    exact .finish ⟨he.cont,fun s => hsub (he.deep s),he.chamber,he.segment,he.left,he.right⟩ hl hm hr
  | fork _ _ left right => exact .fork left right

theorem forced (g : Tiled t A B) (mark : a.Marked t)
    {x y : ℂ} {γ : Path x y} (h : Draw p O o r u v γ)
    (legal : a.Legal (m+1) l u v r) : Draw p (p.outer t g.hn (a.oldTiles t m)) o r u v γ := by
  induction h generalizing l with
  | finish he hl hm hr =>
    cases legal with
    | finish ray => exact .finish (trim_outer p g mark ray he) hl hm hr
  | fork _ _ left right =>
    cases legal with
    | fork _ _ l r => exact .fork (left l) (right r)

theorem compact_clear (g : Tiled t A B) (a : Address w V)
    {C : Set H} (hc : IsCompact C) :
    ∀ᶠ l in atTop, Disjoint C (p.outer t g.hn (a.oldTiles t l)) := by
  have hv : Continuous (fun x : H => p.M⁻¹.mulVec x.val) :=
    (p.M⁻¹).mulVecLin.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hK := closed_H.isClosedEmbedding_subtypeVal.isCompact_preimage (hc.image hv)
  have ht := g.lf.finite_nonempty_inter_compact hK
  letI := ht.fintype
  filter_upwards [eventually_all.mpr (fun j : ↥ht.toFinset => a.seen (t := t) j.val)] with l hl
  apply Set.disjoint_left.mpr
  rintro x hx ⟨j,hj,y,rfl⟩
  apply hj (hl ⟨j,ht.mem_toFinset.mpr ?_⟩)
  refine ⟨_,⟨y,rfl⟩,_,hx,?_⟩
  change p.M⁻¹.mulVec (p.M.mulVec ((t j).point g.hn y).val) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [p.det]; exact isUnit_one),
    Matrix.one_mulVec]

theorem paths (g : Tiled t A B) (ho : p.Inside o) (mark : a.Marked t)
    (ha : A ∈ a.level 0) (hb : B ∈ a.level 0)
    (h : a.atRim 0 u v) (hu : Off A B u) (hv : Off A B v)
    {C : Set H} (hc : IsCompact C) :
    ∀ᶠ m in atTop, (∃ r, a.Legal (m+1) 0 u v r) ∧
      ∀ r, a.Legal (m+1) 0 u v r →
      (∃ γ : Path (p.z u) (p.z v), Draw p Set.univ o r u v γ) ∧
      ∀ γ : Path (p.z u) (p.z v), Draw p Set.univ o r u v γ →
        Draw p Cᶜ o r u v γ ∧ (∀ i, γ i ≠ 0) ∧ variation γ = (p.z v / p.z u).arg ∧
        |variation γ| < Real.pi := by
  filter_upwards [eventual p g ho mark ha hb h hu hv,compact_clear p g a hc] with m hm hC
  refine ⟨hm.1,fun r legal => ?_⟩
  obtain ⟨⟨γ,hγ⟩,all⟩ := hm.2 r legal
  refine ⟨⟨γ,Draw.restrict p hγ (Set.subset_univ _)⟩,fun η hη => ?_⟩
  have e := forced p g mark hη legal
  exact ⟨Draw.restrict p e (fun x hx hc => Set.disjoint_left.mp hC hc hx),all η e⟩

end Address
end CFMPA.Quant.Physical.Tower
