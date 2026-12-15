import Lean_Code.Proofs.Family.ObserverLayer
import Lean_Code.Proofs.Sharp.Feet

/-! Bounded arcs of an arbitrary marked block can be used as leaves. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.Marking Set Filter Topology
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

variable (p : Poles n a b)

structure Bent (t : J → Tile n) (D : Set J) (B : ℝ) (c d : W) (e : I → H) : Prop where
  cont : Continuous e
  chamber : ∀ u, e u ∈ wallRegion p.vec
  left : e 0 ∈ plane (p.vec c)
  right : e 1 ∈ plane (p.vec d)
  diam : ∀ u v, -lorentz (e u).val (e v).val ≤ B
  edge : ∃ j∉D, ∃ i k, i ≠ k ∧ (t j).label i=c ∧ (t j).label k=d

inductive BentViewed (t : J → Tile n) (D : Set J) (B : ℝ) (o : H) :
    W → W → ∀ {x y : ℂ}, Path x y → Prop
  | start {c d x u v y} {l : Path x u} {m : Path u v} {r : Path v y} {e : I → H}
      (f : FaceAt t a b c d d) (he : p.Bent t D B c d e)
      (hl : ∀ i, 0 < (l i / p.z c).re)
      (hm : ∀ i, m i = p.view o (e i))
      (hr : ∀ i, 0 < (r i / p.z d).re) :
      BentViewed t D B o c d ((l.trans m).trans r)
  | split {c w d x v y} {γ : Path x v} {η : Path v y}
      (f : FaceAt t a b c w d)
      (l : BentViewed t D B o c w γ) (r : BentViewed t D B o w d η) :
      BentViewed t D B o c d (γ.trans η)

end CFMPA.Quant.Axis.Poles
