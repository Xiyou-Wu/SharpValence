import Lean_Code.Proofs.Cover.System

/-! R2 §3 lines 378–385. Each neighborhood is evenly covered by
pairwise disjoint open sheets indexed by the fiber over its center. -/
noncomputable section
namespace CFMPA.Cover.Charts.System
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.Spec
open Set Function

variable {T B E : Type} {P : Pairing T} [TopologicalSpace E] (S : System P B E)

def window (R : Finset ℝ) (z : FixedCore P) : Set (FixedCore P) :=
  {w | ∃ t x y, base P t x = z ∧ base P t y = w ∧ Near R x y}

theorem image_sheet (R : Finset ℝ) (u : E) :
    S.p '' S.sheet R u = window R (S.p u) := by
  ext w
  constructor
  · rintro ⟨v,⟨b,x,y,rfl,rfl,hn⟩,rfl⟩
    exact ⟨_,x,y,(S.project b x).symm,(S.project b y).symm,hn⟩
  · rintro ⟨t,x,y,he,rfl,hn⟩
    obtain ⟨b,rfl,hb⟩ := S.lift_rep t x he.symm
    exact ⟨_,⟨b,x,y,hb,rfl,hn⟩,S.project b y⟩

theorem sheet_inj {R : Finset ℝ} {u : E}
    (h : ∀ t x, base P t x = S.p u → Fits R x) : InjOn S.p (S.sheet R u) := by
  rintro v hv _ ⟨c,x,y,hu,rfl,hn⟩ he
  obtain ⟨b,x',hb,hx',hv',hn'⟩ := S.follow hv (S.label c) y (he.trans (S.project c y))
  have eq : x' = x := near_unique
    (h _ _ ((S.project b x').symm.trans (congrArg S.p hx')))
    (h _ _ ((S.project c x).symm.trans (congrArg S.p hu))) hn' hn
  subst x'
  exact hv'.symm.trans (S.unique b c x hb (hx'.trans hu.symm) y)

theorem apart {R : Finset ℝ} {z : FixedCore P}
    (h : ∀ t x, base P t x = z → Fits R x)
    {u v : E} (hu : S.p u = z) (hv : S.p v = z) (hne : u ≠ v) :
    Disjoint (S.sheet R u) (S.sheet R v) := by
  apply disjoint_left.mpr
  rintro w ⟨b,x,y,rfl,hy,hn⟩ ⟨c,x',y',rfl,hy',hn'⟩
  obtain ⟨a,ha,ha'⟩ := S.transfer b c x y y' R (hy.trans hy'.symm) hn
  have he : a = x' := near_unique
    (h _ _ ((S.project c a).symm.trans ((congrArg S.p ha).trans hu)))
    (h _ _ ((S.project c x').symm.trans hv)) ha' hn'
  subst a
  exact hne ha.symm

theorem covering (h : Surjective S.label) : IsCoveringMap S.p := by
  intro z
  obtain ⟨R,hR⟩ := base_fits P z
  obtain ⟨u,hu⟩ := S.onto h z
  let I := {v | S.p v = z}
  let U : I → Set E := fun v => S.sheet R v.val
  letI : TopologicalSpace ↥I := ⊥
  letI : DiscreteTopology ↥I := ⟨rfl⟩
  letI : Nonempty ↥I := ⟨⟨u,hu⟩⟩
  letI : Nonempty (FixedCore P → E) := ⟨fun _ => u⟩
  have im (v : I) : S.p '' U v = window R z :=
    (S.image_sheet R v.val).trans (congrArg (window R) (show S.p v.val = z from v.property))
  have ho : IsOpen (window R z) := by
    rw [← im ⟨u,hu⟩]
    exact S.map_open _ (S.sheet_open _ _)
  have hopen (v : I) {W : Set (FixedCore P)} (hw : W ⊆ window R z) :
      IsOpen W ↔ IsOpen (S.p ⁻¹' W ∩ U v) := by
    refine ⟨fun hh => (hh.preimage S.cont).inter (S.sheet_open _ _),fun hh => ?_⟩
    have H := S.map_open _ hh
    rwa [image_preimage_inter,im,inter_eq_self_of_subset_left hw] at H
  have hi (v : I) : InjOn S.p (U v) :=
    S.sheet_inj fun t x hx => hR _ _ (hx.trans v.property)
  have hs (v : I) : SurjOn S.p (U v) (window R z) := (im v).ge
  have hd : Pairwise (Disjoint on U) :=
    fun {v w} ne => S.apart hR v.property w.property (fun e => ne (Subtype.ext e))
  have ha : S.p ⁻¹' window R z ⊆ ⋃ v, U v := by
    rintro w ⟨t,x,y,hx,hy,hn⟩
    obtain ⟨b,rfl,hb⟩ := S.lift_rep _ _ hy.symm
    exact mem_iUnion.mpr ⟨⟨_,(S.project b x).trans hx⟩,b,x,y,rfl,hb,hn⟩
  let tr := IsOpen.trivializationDiscrete (f := S.p) U _ ho hopen hi hs hd ha
  have hcenter : z ∈ tr.baseSet := by
    change z ∈ window R z
    rw [← im ⟨u,hu⟩]
    exact ⟨u,S.sheet_center R u,hu⟩
  exact (IsEvenlyCovered.of_trivialization (t := tr) hcenter).to_isEvenlyCovered_preimage
end CFMPA.Cover.Charts.System
