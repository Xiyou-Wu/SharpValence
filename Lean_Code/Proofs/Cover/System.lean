import Lean_Code.Proofs.Cover.Near
import Mathlib.Topology.Covering.Basic

/-! R2 §3 lines 378–385. A local chart criterion for a covering,
allowing repeated global identifications of the same face or edge.
The lifting condition in the criterion concerns individual paired
faces only; arbitrary seam chains are handled below. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.Spec
open Set Function

structure System {T : Type} (P : Pairing T) (B E : Type) [TopologicalSpace E] where
  label : B → T
  chart : B → Model → E
  surj : ∀ w, ∃ b y, chart b y = w
  open_iff : ∀ W, IsOpen W ↔ ∀ b, IsOpen (chart b ⁻¹' W)
  compatible : ∀ b c x y, chart b x = chart c y → base P (label b) x = base P (label c) y
  transfer : ∀ b c x y z R, chart b y = chart c z → Near R x y →
    ∃ x', chart c x' = chart b x ∧ Near R x' z
  mate : ∀ b i, ∃ c, label c = P.mate (label b) i ∧
    ∀ x : Model, x.val i = 0 → chart c (moved (P.label (label b) i) x) = chart b x
  unique : ∀ b c x, label b = label c → chart b x = chart c x →
    ∀ y, chart b y = chart c y

namespace System
variable {T B E : Type} {P : Pairing T} [TopologicalSpace E] (S : System P B E)

def p (w : E) : FixedCore P :=
  base P (S.label (S.surj w).choose) (S.surj w).choose_spec.choose

@[simp] theorem project (b : B) (x : Model) : S.p (S.chart b x) = base P (S.label b) x :=
  S.compatible _ _ _ _ (S.surj _).choose_spec.choose_spec

theorem cont : Continuous S.p := by
  apply continuous_def.mpr
  intro W h
  refine (S.open_iff _).mpr fun b => ?_
  rw [← preimage_comp,show S.p ∘ S.chart b = base P (S.label b) from funext (S.project b)]
  exact h.preimage (continuous_quot_mk.comp (continuous_sigmaMk (i := S.label b)))

theorem onto (h : Surjective S.label) : Surjective S.p := by
  intro z
  obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep z
  obtain ⟨b,rfl⟩ := h t
  exact ⟨_, S.project b x⟩

def sheet (R : Finset ℝ) (u : E) : Set E :=
  {w | ∃ b x y, S.chart b x = u ∧ S.chart b y = w ∧ Near R x y}

theorem sheet_center (R : Finset ℝ) (u : E) : u ∈ S.sheet R u := by
  obtain ⟨b,x,h⟩ := S.surj u
  exact ⟨b,x,x,h,h,near_self _ _⟩

theorem sheet_open (R : Finset ℝ) (u : E) : IsOpen (S.sheet R u) := by
  refine (S.open_iff _).mpr fun c => isOpen_iff_forall_mem_open.mpr ?_
  rintro z ⟨b,x,y,rfl,hy,h⟩
  obtain ⟨x',he,hn⟩ := S.transfer b c x y z R hy h
  exact ⟨_,fun w hw => ⟨c,x',w,he,rfl,hw⟩,near_open R x',hn⟩

theorem follow {R : Finset ℝ} {u w : E} (hw : w ∈ S.sheet R u)
    (t : T) (z : Model) (e : S.p w = base P t z) :
    ∃ b x, S.label b = t ∧ S.chart b x = u ∧ S.chart b z = w ∧ Near R x z := by
  obtain ⟨b,x,y,hx,hy,h⟩ := hw
  have he : base P (S.label b) y = base P t z := (S.project b y).symm.trans
    ((congrArg S.p hy).trans e)
  refine seam_property (standard_compatible P)
    (fun v => ∃ c a, S.label c = v.1 ∧ S.chart c a = u ∧ S.chart c v.2 = w ∧ Near R a v.2)
    ?_ he ⟨b,x,rfl,hx,hy,h⟩
  intro a d had
  cases had with
  | face t i v =>
    rintro ⟨c,x,(ht : S.label c = t),hu,hv,hn⟩
    subst t
    obtain ⟨d,hd,hm⟩ := S.mate c i
    exact ⟨d,_,hd,(hm x (near_zero hn i v.property.2)).trans hu,
      (hm ⟨v.val,v.property.1⟩ v.property.2).trans hv,near_moved hn _⟩

theorem lift_rep {w : E} (t : T) (y : Model) (e : S.p w = base P t y) :
    ∃ b, S.label b = t ∧ S.chart b y = w := by
  obtain ⟨b,_,h,_,h',_⟩ := S.follow (S.sheet_center ∅ w) t y e
  exact ⟨b,h,h'⟩

theorem map_open : IsOpenMap S.p := by
  intro W hW
  refine base_open _ _ fun t => isOpen_iff_forall_mem_open.mpr ?_
  rintro y ⟨w,hw,he⟩
  obtain ⟨b,rfl,hb⟩ := S.lift_rep t y he
  exact ⟨_,fun x hx => ⟨S.chart b x,hx,S.project b x⟩,(S.open_iff W).mp hW b,
    show S.chart b y ∈ W by rwa [hb]⟩
end System
end CFMPA.Cover.Charts
