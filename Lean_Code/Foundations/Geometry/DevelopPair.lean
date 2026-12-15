import Lean_Code.Foundations.Geometry.DevelopRead
import Lean_Code.Foundations.Descent.TileMembers

/-! The finite representatives need converge only in their lifted lengths.
The normalized wall vectors are extracted independently in each connected
component, with all relabeling identities coming from the actual galleries. -/

noncomputable section
namespace CFMP7.Combinatorics.Growing
open Flags Assembly Component Filter Frame.Develop
open scoped Classical Topology

variable {T : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T} {Q : Pairing T}
  {r : Relabel P (Glue.pairing Q)} {l : E Q → ℝ} {φ : ℕ → ℕ}

theorem pair_development (g : Growing r) (p : ∀ n i, (g.w n i).l.Rep)
    (h7 : Spec.Seven P) (hl : (canonical Q r).up.LimitData l)
    (hφ : StrictMono φ) (hL : Tendsto ((fun n => g.lengths n (p n)) ∘ φ) atTop (𝓝 l))
    (hf : ∀ n b, (g.w n b).FullFaces) (hs : ∀ n b, Shellable (g.w n b).l.ball)
    (hp : ∀ n b t, t ∈ (g.w n b).l.ball.blocks → 0 < Ball.A (p n b).val t) :
    (canonical Q r).up.PairDevelopment l := by
  apply g.pairs_of_members h7 hl
  rintro b ⟨j⟩
  let d := g.stages p b hl hφ hL (fun n => hf n b) (fun n => hs n b) (fun n => hp n b)
  obtain ⟨_,h0,h1⟩ := d.boost_bounds j
  obtain ⟨n,t,hn,hA,hlabel,hsep⟩ := (d.layout j).develop (shape_ordinary hl) j h0 h1
  exact ⟨n,t,hn,hsep,hlabel,fun k => (congrArg Frame.slots (hA k)).trans (shape_slots hl k)⟩

end CFMP7.Combinatorics.Growing
