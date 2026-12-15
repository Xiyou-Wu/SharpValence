import Lean_Code.Proofs.Cover.Cycle
import Lean_Code.Foundations.Combinatorics.SeedStar
import Lean_Code.Foundations.Combinatorics.StoneGallery

/-! R2 §3 lines 291–358. Iterated growth with the actual CFMP7 collars.
Every generation is a simplicial ball in barycentric realization, carries
all its vertices on the outside and has front valence at most three. -/
noncomputable section
namespace CFMPA.Cover.Layers
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Combinatorics.Expansion
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {U : Type} [Fintype U] {A : Flags.Pairing U}

structure Generation (src dst : Stage A) extends Stage.Link src dst where
  layer : Collar (enlarge inc src.ball) (F src.ball) (I src.ball)
  full : layer.Full
  done : layer.Done dst.ball
  left : ∀ i, layer.a i = inc (Expansion.A i)
  right : ∀ i, layer.b i = inc (Expansion.B i)

theorem generation (large : ∀ e, 7 ≤ target A e) (src : Stage A) :
    ∃ dst, Nonempty (Generation src dst) := by
  obtain ⟨dst,inc,layer,keep,same,full,done,left,right⟩ := src.advance_layer large
  have closed (x y) : ¬rim dst.ball (inc x) (inc y) := fun hr =>
    layer.no_old full done hr ((used_iff inc).mpr ⟨x,src.used x,rfl⟩)
      ((used_iff inc).mpr ⟨y,src.used y,rfl⟩)
  exact ⟨dst,⟨⟨⟨inc,keep,done.sub,same,closed⟩,layer,full,done,left,right⟩⟩⟩

theorem private_count {src dst : Stage A} (g : Generation src dst) (i : I src.ball) :
    let a := valence src.ball (Expansion.A i) (Expansion.B i)
    let d := valence dst.ball (g.layer.a i) (g.layer.b i)
    a ≤ 3 ∧ 7 ≤ d ∧ 2 ≤ d-a-2 ∧ (g.layer.L i).length + 1 = d-a-2 := by
  have h : valence src.ball (Expansion.A i) (Expansion.B i) = g.layer.k i+1 := by
    rw [← valence_enlarge g.inc,← g.left,← g.right]
    exact (g.layer.p i).c.degree (g.layer.p i).chain (g.layer.p i).allSeg
  dsimp only
  rw [h,(g.done.filled i).2,g.layer.count]
  have := g.layer.short i
  have := g.layer.high i
  omega

structure Series (A : Flags.Pairing U) where
  stage : ℕ → Stage A
  next : ∀ n, Generation (stage n) (stage (n+1))

theorem series (large : ∀ e, 7 ≤ target A e) (start : Stage A) :
    ∃ s : Series A, s.stage 0 = start := by
  let stage : ℕ → Stage A := Nat.rec start (fun _ x => (generation large x).choose)
  exact ⟨⟨stage,fun n => Classical.choice (generation large (stage n)).choose_spec⟩,rfl⟩

theorem ball_front (src : Stage A) :
    Nonempty (↥(body src.ball) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) ∧
    (∀ x, ∃ y z, outer src.ball x y z) ∧
    (∀ x y, rim src.ball x y → valence src.ball x y ≤ 3) := by
  refine ⟨src.ok.1,src.ok.2.1,?_⟩
  intro x y hr
  obtain ⟨_,_,k,hk,⟨p⟩⟩ := src.short x y hr
  have he : valence src.ball x y = k + 1 := p.c.degree p.chain p.allSeg
  omega

namespace Series
variable (s : Series A)

theorem mono : Monotone (fun n => (s.stage n).seen) :=
  monotone_nat_of_le_succ (fun n => (s.next n).toLink.keep)

theorem reaches {u v : Sheet A} (hu : u ∈ (s.stage 0).seen)
    (hv : Gallery (restricted A) u v) : ∃ n, v ∈ (s.stage n).seen := by
  induction hv with
  | start => exact ⟨0,hu⟩
  | step _ i ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,(s.next n).toLink.add hn i⟩

theorem tail (z : (s.stage 0).Cell) :
    ∃ m : ℕ, ∃ q : Chain A ((Component.mark A).label ((s.stage 0).tag z)),
      ∀ n, q.stage n = s.stage (m+n) := by
  let u := (s.stage 0).tag z
  let a := (Component.mark A).label u
  obtain ⟨v,hv,he⟩ := Gallery.lift (Component.mark A) (u := u) (Gallery.anchored A a).symm
  obtain ⟨m,c,hc⟩ := s.reaches (u := u) ⟨z,rfl⟩ hv
  refine ⟨m,⟨fun n => s.stage (m+n),c,?_,fun n => (s.next (m+n)).toLink⟩,fun _ => rfl⟩
  exact (congrArg (Component.mark A).label hc).trans he

theorem tag_injective (n : ℕ) : Function.Injective (s.stage n).tag := by
  obtain ⟨z,hz,_⟩ := (s.stage 0).used (Classical.arbitrary _)
  obtain ⟨m,q,hq⟩ := s.tail ⟨z,hz⟩
  have later : Function.Injective (s.stage (m+n)).tag := by
    rw [← hq]
    exact q.tag_injective n
  suffices ∀ k, Function.Injective (s.stage (k+n)).tag → Function.Injective (s.stage n).tag from
    this m later
  intro k
  induction k with
  | zero => rw [Nat.zero_add]; exact id
  | succ k ih =>
    rw [Nat.succ_add]
    intro inj
    apply ih
    intro a b eq
    let l := (s.next (k+n)).toLink
    exact l.lift_inj (inj (by rw [l.tag_lift,l.tag_lift,eq]))

end Series
end CFMPA.Cover.Layers
