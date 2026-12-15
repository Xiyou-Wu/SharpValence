import Lean_Code.Proofs.Sharp.Transfer
import Lean_Code.Foundations.Shared.Spec
import Mathlib.Analysis.Convex.PathConnected

/-! A one-vertex gluing has connected core and connected truncation boundary.
The proof works for arbitrary compatible Gram data, including the fixed model. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Realization CFMP7.Spec
open scoped Classical

variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

theorem blend_row (A : Realization.Gram) (x y : Vec) (a b : ℝ) (i : Idx) :
    row A (a • x + b • y) i = a * row A x i + b * row A y i := by
  simp [row, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem convex_piece (A : Realization.Gram) : Convex ℝ {x | Block A x} := by
  intro x hx y hy a b ha hb h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.nonneg i)) (mul_nonneg hb (hy.nonneg i)), ?_, ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.total, hy.total, h]
  · intro i
    rw [blend_row]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.cut i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy.cut i))

def patch (A : Realization.Gram) (i : Idx) (cut : Bool) : Set Vec :=
  {x | Block A x ∧ (cut = true → row A x i = 0)}

theorem connected_patch (A : Realization.Gram) (i : Idx) (cut : Bool) :
    IsConnected (patch A i cut) := by
  have hc : Convex ℝ (patch A i cut) := by
    intro x hx y hy a b ha hb h
    exact ⟨convex_piece A hx.1 hy.1 ha hb h, fun hi => by
      rw [blend_row, hx.2 hi, hy.2 hi, mul_zero, mul_zero, add_zero]⟩
  obtain ⟨j,hj⟩ := (show ∀ i : Idx, ∃ j, i ≠ j by decide) i
  exact hc.isConnected ⟨corner A i j, (corner_mem A hj).1, fun _ => (corner_mem A hj).2⟩

variable (p : Compatible P G) (cut : Bool)

def tiled (x : Corner T) : Set (Glued p) := {z | ∃ y : Piece (G x.1),
  (cut = true → row (G x.1) y.val x.2 = 0) ∧ point p x.1 y = z}

theorem connected_tiled (x : Corner T) : IsConnected (tiled p cut x) := by
  let f : patch (G x.1) x.2 cut → Piece (G x.1) := fun y => ⟨y.val,y.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hp : Continuous (point p x.1) :=
    continuous_quot_mk.comp (@continuous_sigmaMk T (fun r => Piece (G r)) _ x.1)
  have he : tiled p cut x = Set.range (point p x.1 ∘ f) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y.val, y.property, hy⟩, rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨f y,y.property.2,rfl⟩
  letI : ConnectedSpace (patch (G x.1) x.2 cut) :=
    isConnected_iff_connectedSpace.mp (connected_patch _ _ _)
  rw [he]
  exact isConnected_range (hp.comp hf)

theorem adjacent_tiled {x y : Corner T} (h : Along P x y) :
    (tiled p cut x ∩ tiled p cut y).Nonempty := by
  cases h with
  | face t i j ji =>
    obtain ⟨k,ki,jk⟩ := (show ∀ i j : Idx, ∃ k, k ≠ i ∧ j ≠ k by decide) i j
    have hc := corner_mem (G t) jk
    let a : Face (G t) i := ⟨corner (G t) j k,hc.1,
      by simp [corner, scale, ray, Ne.symm ji, Ne.symm ki]⟩
    let b := (p t i).faceEquiv a
    refine ⟨point p t ⟨a.val,a.property.1⟩, ⟨_, fun _ => hc.2, rfl⟩,
      ⟨b.val,b.property.1⟩, fun _ => ?_, (glued_pair p t i a).symm⟩
    exact ((p t i).row_move a.property.2 ji).trans hc.2

theorem connected_union [Nonempty T] (ho : OneVertex P) :
    IsConnected (⋃ x, tiled p cut x) := by
  let R (x y : Corner T) := (tiled p cut x ∩ tiled p cut y).Nonempty
  apply IsConnected.iUnion_of_reflTransGen (connected_tiled p cut)
  intro x y
  suffices Relation.ReflTransGen R x y ∧ Relation.ReflTransGen R y x from this.1
  induction ho x y with
  | rel x y h =>
    have ht := adjacent_tiled p cut h
    exact ⟨.single ht, .single (by unfold R; rw [Set.inter_comm]; exact ht)⟩
  | refl _ => exact ⟨.refl,.refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1,h2.2.trans h1.2⟩

theorem connected_boundary [Nonempty T] (ho : OneVertex P) :
    IsConnected (boundary p) := by
  have he : boundary p = ⋃ x, tiled p true x := by
    ext z
    constructor
    · rintro ⟨t,y,i,h,rfl⟩
      exact Set.mem_iUnion.mpr ⟨(t,i),y,fun _ => h,rfl⟩
    · intro hz
      obtain ⟨⟨t,i⟩,y,h,rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨t,y,i,h rfl,rfl⟩
  rw [he]
  exact connected_union p true ho

theorem connected_core [Nonempty T] (ho : OneVertex P) :
    ConnectedSpace (Glued p) := by
  have he : (⋃ x, tiled p false x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using Quot.inductionOn with
    | _ y => exact Set.mem_iUnion.mpr ⟨(y.1,0),y.2,by simp,rfl⟩
  exact connectedSpace_iff_univ.mpr (he ▸ connected_union p false ho)

end CFMPA.Sharp
