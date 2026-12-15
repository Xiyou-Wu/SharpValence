import Lean_Code.Foundations.Geometry.SeamFiber
import Lean_Code.Foundations.Geometry.FacePatch

noncomputable section
namespace CFMP7.Frame
open Realization Hyperbolic Spec Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
  {t s : T} {i j : Idx} {h : Ordinary (G t)} {g : Ordinary (G s)}
  {F L : Vec ≃ₗ[ℝ] V4} {r : ℝ} {x : Body (G t) h} {y : Body (G s) g}

def rawPoint (G : T → Realization.Gram) {t : T} {h : Ordinary (G t)}
    (z : Body (G t) h) : Pieces G := ⟨t,z.pt⟩

theorem raw_open (x : Body (G t) h) (r : ℝ) :
    IsOpen (rawPoint G '' ball x r) := by
  have H := (chartHomeomorph (G t) h).symm.isOpenMap (ball x r) isOpen_ball
  rw [show rawPoint G (t := t) (h := h) = (@Sigma.mk T (fun u => Piece (G u)) t) ∘
    (chartHomeomorph (G t) h).symm from rfl,Set.image_comp]
  exact isOpenMap_sigmaMk _ H

theorem raw_inj : Function.Injective (rawPoint G (t := t) (h := h)) := by
  intro u v e
  have eq : u.pt = v.pt := Sigma.mk.inj e |>.2 |> eq_of_heq
  exact (identify _ h).symm.injective eq

theorem raw_disjoint (ne : rawPoint G x ≠ rawPoint G y) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint (rawPoint G '' ball x δ) (rawPoint G '' ball y δ) := by
  obtain ⟨U,V,ho,hv,hx,hy,hd⟩ := t2_separation ne
  have H (s : T) (g : Ordinary (G s)) : Continuous (rawPoint G (t := s) (h := g)) :=
    continuous_sigmaMk.comp (chartHomeomorph (G s) g).symm.continuous
  obtain ⟨a,ha,hu⟩ := Metric.isOpen_iff.mp (ho.preimage (H t h)) x hx
  obtain ⟨b,hb,hw⟩ := Metric.isOpen_iff.mp (hv.preimage (H s g)) y hy
  exact ⟨min a b,lt_min ha hb,hd.mono
    (Set.image_subset_iff.mpr ((ball_subset_ball (min_le_left _ _)).trans hu))
    (Set.image_subset_iff.mpr ((ball_subset_ball (min_le_right _ _)).trans hw))⟩

def Joins (c : Compatible P G) (x : Body (G t) h) (i : Idx)
    (y : Body (G s) g) (j : Idx) (F L : Vec ≃ₗ[ℝ] V4) (r : ℝ) :=
  ∀ u ∈ ball x r, u.pt.val i = 0 →
    ∃ v ∈ ball y r, v.pt.val j = 0 ∧ Seam c (rawPoint G u) (rawPoint G v) ∧
      place L v = place F u

variable {c : Compatible P G}

theorem join_pair {σ : Equiv.Perm Idx} (m : Matches (G t) (G s) i σ)
    (hy : y.pt.val = move σ x.pt.val) (hx : x.pt.val i = 0)
    (hc : ∀ (u : Body (G t) h) (v : Body (G s) g), u.pt.val i = 0 →
      v.pt.val = move σ u.pt.val → Seam c (rawPoint G u) (rawPoint G v))
    (hm : ∀ u : Vec, u i = 0 → L (normalize (G s) (move σ u)) = F (normalize (G t) u)) :
    Joins c x i y (σ i) F L r ∧ Joins c y (σ i) x i L F r := by
  let e := sideIsometry h g m
  let X : Side _ h i := ⟨x,hx⟩
  have he : (e X).val = y := by
    apply (identify _ g).symm.injective
    exact Subtype.ext hy.symm
  have mem (u : Side _ h i) : (e u).val ∈ ball y r ↔ u.val ∈ ball x r := by
    rw [← he,mem_ball,mem_ball]
    change dist (e u) (e X) < r ↔ dist u X < r
    rw [e.dist_eq]
  constructor
  · intro u hu hi
    let a : Side _ h i := ⟨u,hi⟩
    exact ⟨_,(mem a).mpr hu,(e a).property,hc _ _ hi rfl,hm _ hi⟩
  · intro v hv hj
    obtain ⟨a,ha⟩ := e.surjective (⟨v,hj⟩ : Side _ g (σ i))
    have ev := congrArg Subtype.val ha
    change (e a).val = v at ev
    subst v
    exact ⟨_,(mem a).mp hv,a.property,seam_reverse c (hc _ _ a.property rfl),(hm _ a.property).symm⟩

end CFMP7.Frame
