import Lean_Code.Proofs.Cover.WallDeck

/-! The inverse image of a single wall in a connected boundary patch is
clopen. Removing this wall leaves strict inequalities and hence gives
an open neighborhood disjoint from all other walls. -/
noncomputable section
namespace CFMPA.Family.Weak.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
open scoped Classical
variable {T U : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)} (M : CFMPA.Family.Weak.Model c d)

theorem unique_panel {B : Type} [TopologicalSpace B] [ConnectedSpace B]
    (F : B → wallRegion M.n) (hF : Continuous F)
    (h : ∀ x, M.π (F x) ∈ Spec.boundary c) :
    ∃! i, ∀ x, lorentz (vec (F x)) (M.n i) = 0 := by
  obtain ⟨x⟩ := ‹ConnectedSpace B›.toNonempty
  obtain ⟨i,hi⟩ := (M.projection_boundary _).mp (h x)
  let rest : {j // i ≠ j} → V4 := fun j => M.n j.val
  let W := {y | lorentz (vec (F y)) (M.n i) = 0}
  have hw : IsClopen W := by
    refine ⟨isClosed_eq ((continuous_wall _).comp hF.subtype_val) continuous_const,?_⟩
    have eq : W = (fun z => (F z).val) ⁻¹' interior (wallRegion rest) := by
      ext z
      constructor
      · intro hz
        exact wall_interior (n:=rest) (fun j => M.hn.1 j)
          (fun j k ne => (M.hn.2 _ _ (fun h => ne (Subtype.ext h))).1)
          (fun j => M.hn.strict j.property hz)
      intro hz
      obtain ⟨j,hj⟩ := (M.projection_boundary _).mp (h z)
      by_cases he : i = j
      · subst j;exact hj
      exact (wall_not_int (n:=rest) (i:=⟨j,he⟩) (M.hn.1 j) hj hz).elim
    rw [eq]
    exact isOpen_interior.preimage hF.subtype_val
  refine ⟨i,fun y => (show y ∈ W by rw [hw.eq_univ ⟨x,hi⟩];trivial),fun j hj => ?_⟩
  exact by_contra fun ne => (M.hn.strict (Ne.symm ne) hi).ne (hj x)

open Kernel

def panel (i : Idx) := {x : Vec | Block standard x ∧ row standard x i = 0}
def side (i : Idx) := {x : Vec | Block standard x ∧ x i = 0}
def blockSet := {x : Vec | Block standard x}

theorem convex_block : Convex ℝ blockSet := by
  intro x hx y hy a b ha hb he
  rw [blockSet,mem_setOf,standard_block] at hx hy ⊢
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
    by rw [hx.2.1,hy.2.1,mul_one,mul_one,he],fun i =>
    (add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 i) ha)
      (mul_le_mul_of_nonneg_left (hy.2.2 i) hb)).trans_eq (by rw [← add_mul,he,one_mul])⟩

theorem panel_coord (x : Vec) (h : Block standard x) (i : Idx) :
    row standard x i = 0 ↔ x i = 2/3 := by
  rw [standard_row,show mass x = 1 from h.total]
  constructor <;> intro H <;> linarith

theorem convex_panel (i : Idx) : Convex ℝ (panel i) := by
  rintro x ⟨hx,h⟩ y ⟨hy,h'⟩ a b ha hb he
  have H := convex_block hx hy ha hb he
  refine ⟨H,(panel_coord _ H i).mpr ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    (panel_coord _ hx _).mp h,(panel_coord _ hy _).mp h',← add_mul,he,one_mul]

theorem convex_side (i : Idx) : Convex ℝ (side i) := by
  rintro x ⟨hx,h⟩ y ⟨hy,h'⟩ a b ha hb he
  exact ⟨convex_block hx hy ha hb he,by simp [h,h']⟩

theorem corner (i j : Idx) (ne : j ≠ i) : ∃ x ∈ panel j, x ∈ side i := by
  obtain ⟨k,ki,kj⟩ := (by decide : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j) i j
  let x : Vec := fun l => if l = j then 2/3 else if l = k then 1/3 else 0
  have hx : Block standard x := by
    refine (standard_block _).mpr ⟨fun l => ?_,?_,fun l => ?_⟩
    · unfold x;split_ifs <;> norm_num
    · have h : ∑ l, x l = ∑ l ∈ ({j,k} : Finset Idx), x l :=
        (Finset.sum_subset (Finset.subset_univ _) (fun l _ h => by
          simp at h; simp [x,h])).symm
      rw [h,Finset.sum_pair kj.symm]
      norm_num [x,kj]
    unfold x;split_ifs <;> norm_num
  exact ⟨x,⟨hx,(panel_coord _ hx _).mpr (by simp [x])⟩,hx,by simp [x,ne.symm,ki.symm]⟩

theorem lift_block (Q : Pairing U) (e : FixedCore Q ≃ₜ Glued c) (u : U) :
    ∃ F : Piece standard → wallRegion M.n, Continuous F ∧
      ∀ x, M.π (F x) = e (point (standard_compatible Q) u x) := by
  let x : Piece standard := ⟨fun _ => 1/4,(standard_block _).mpr (by norm_num [Idx])⟩
  letI : ContractibleSpace (Piece standard) := convex_block.contractibleSpace ⟨_,x.property⟩
  letI : LocPathConnectedSpace (Piece standard) := Convex.locPathConnectedSpace _ convex_block
  let g : C(Piece standard,Glued c) :=
    ⟨fun y => e (point (standard_compatible Q) u y),
      e.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk (i := u)))⟩
  obtain ⟨y,hy⟩ := M.proj.onto (g x)
  obtain ⟨F,⟨_,h⟩,_⟩ := M.proj.cover.existsUnique_continuousMap_lifts g x y hy
  exact ⟨F,F.continuous,congrFun h⟩
end CFMPA.Family.Weak.Model
