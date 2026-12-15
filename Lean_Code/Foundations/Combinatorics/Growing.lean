import Lean_Code.Foundations.Combinatorics.WindowRead

/-! R1 §6. From a growing family of finite subcomplexes one obtains
the actual eventual readout and inner-edge parts of the canonical tower.
The representatives are arbitrary and may change at every stage. -/
noncomputable section
namespace CFMP7.Combinatorics
open Flags Assembly Component Filter
open scoped Classical
variable {T : Type} {P : Realization.Pairing T} {Q : Pairing T}
  {r : Relabel P (Glue.pairing Q)}

structure Growing (r : Relabel P (Glue.pairing Q)) where
  w : ℕ → T → Window (Component.mark Q) r
  seed : ∀ i, ∃ u ∈ (w 0 i).seen, (Component.mark Q).label u = Gallery.anchor Q i
  keep : ∀ n i, (w n i).seen ⊆ (w (n+1) i).seen
  add : ∀ n i, ∀ u ∈ (w n i).seen, ∀ a,
    ((restricted Q).mate (u,a)).1 ∈ (w (n+1) i).seen

namespace Growing
abbrev U (Q : Pairing T) := Sheet Q
abbrev E (Q : Pairing T) := Edge (restricted Q)

def idx (u : U Q) := Gallery.anchor Q ((Component.mark Q).label u)
def component (e : E Q) := idx (Marking.start e).1.1

theorem idx_cross (f : Face (U Q)) : idx ((restricted Q).mate f).1 = idx f.1 :=
  Gallery.across Q _ _

theorem idx_linked {z k : Flag (U Q)} (h : Linked (restricted Q) z k) :
    idx k.1.1 = idx z.1.1 := by
  induction h with
  | start => rfl
  | flip _ ih => exact ih
  | @cross k _ ih => exact (idx_cross k.1).trans ih

theorem idx_edge (z : Flag (U Q)) :
    component (edge (restricted Q) z) = idx z.1.1 :=
  idx_linked ((edge_connected _).reach _ _ (Marking.start_edge _))

variable (g : Growing r)
theorem path {i : T} {u v : U Q} (hu : u ∈ (g.w 0 i).seen)
    (h : Gallery (restricted Q) u v) : ∃ n, v ∈ (g.w n i).seen := by
  induction h with
  | start => exact ⟨0,hu⟩
  | step _ a ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,g.add n i _ hn a⟩

theorem eventually_seen (u : U Q) : ∀ᶠ n in atTop, u ∈ (g.w n (idx u)).seen := by
  obtain ⟨v,hv,he⟩ := g.seed (idx u)
  have hc : Gallery Q ((Component.mark Q).label v) ((Component.mark Q).label u) := by
    rw [he]
    exact (Gallery.anchored Q (idx u)).trans (Gallery.anchored Q _)
  obtain ⟨n,hn⟩ := g.path hv (connected_over Q hc)
  have hm : Monotone (fun k => (g.w k (idx u)).seen) :=
    monotone_nat_of_le_succ (fun k => g.keep k _)
  exact (eventually_ge_atTop n).mono fun _ hk => hm hk hn

variable [Fintype T]

theorem finite_fibre (e : E Q) : Finite {k : Flag (U Q) // edge (restricted Q) k = e} := by
  let f := fun k : {k : Flag (U Q) // edge (restricted Q) k = e} =>
    (Component.mark Q).flag k.val
  have hf : Function.Injective f := by
    intro k j he
    exact Subtype.ext ((Component.mark Q).lift_unique (unbranched Q)
      (k.property.trans j.property.symm) he)
  exact Finite.of_injective f hf

theorem full (e : E Q) :
    ∀ᶠ n in atTop, ∀ k, edge (restricted Q) k = e →
      k.1.1 ∈ (g.w n (component e)).seen ∧
        ∀ a, ((restricted Q).mate (k.1.1,a)).1 ∈ (g.w n (component e)).seen := by
  letI := finite_fibre e
  have hh : ∀ᶠ n in atTop, ∀ k : {k : Flag (U Q) // edge (restricted Q) k = e},
      k.val.1.1 ∈ (g.w n (component e)).seen ∧
        ∀ a, ((restricted Q).mate (k.val.1.1,a)).1 ∈ (g.w n (component e)).seen := by
    refine eventually_all.mpr fun k => ?_
    have he := (congrArg component k.property.symm).trans (idx_edge k.val)
    rw [he]
    refine (g.eventually_seen _).and (eventually_all.mpr fun a => ?_)
    have hx := g.eventually_seen ((restricted Q).mate (k.val.1.1,a)).1
    rw [idx_cross] at hx
    exact hx
  exact hh.mono fun _ hn k hk => hn ⟨k,hk⟩

def lengths (n : ℕ) (p : ∀ i, (g.w n i).l.Rep) (e : E Q) : ℝ :=
  Hyperbolic.invCosh ((g.w n (component e)).value (p (component e)) (Marking.start e))

theorem internal (e : E Q) : ∀ᶠ n in atTop,
    let W := g.w n (component e)
    Ball.inner W.l.ball (W.a (Marking.start e)) (W.b (Marking.start e)) := by
  filter_upwards [g.full e] with n hn
  exact (g.w n _).internal
    (fun k hk => (hn k (hk.trans (Marking.start_edge e))).1)
    (fun k hk => (hn k (hk.trans (Marking.start_edge e))).2)

theorem read_flag (z : Flag (U Q)) :
    ∀ᶠ n in atTop, ∀ p,
    Limits.X (g.lengths n p) (edge (restricted Q) z) =
      (g.w n (idx z.1.1)).value (p (idx z.1.1)) z := by
  let e := edge (restricted Q) z
  filter_upwards [g.full e] with n hn p
  have he : component e = idx z.1.1 := idx_edge z
  rw [← he]
  let W := g.w n (component e)
  have hc := W.value_ge_one (p (component e)) (z := Marking.start e)
    (hn _ (Marking.start_edge e)).1
  change Real.cosh (Hyperbolic.invCosh (W.value (p _) (Marking.start e))) = _
  rw [(Hyperbolic.invCosh_hyp hc).1]
  exact W.agree _ (z := z) (fun k hk => (hn k hk).1) _ (Marking.start_edge e)

def exhaustion : (canonical Q r).up.Exhaustion where
  I := T
  level n i := (g.w n i).l
  lengths := g.lengths
  inner e := by
    filter_upwards [g.internal e] with n hn p
    exact ⟨component e,_,_,hn,rfl⟩
  readout u := by
    have hh := eventually_all.mpr (fun i : Fin 6 =>
      g.read_flag (Flags.mark (u,(r.slot ((Component.mark Q).label u,i)).2)))
    filter_upwards [g.eventually_seen u,hh] with n hu hn p
    exact ⟨idx u,(g.w n _).read_block _ hu _ (fun i => hn i p)⟩

end Growing
end CFMP7.Combinatorics

