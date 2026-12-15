import Lean_Code.Foundations.Winding.Handoff
import Lean_Code.Foundations.Flow.Finish
import Lean_Code.Foundations.Annulus.Routes
import Lean_Code.Foundations.Geometry.Short
import Lean_Code.Foundations.Geometry.Length

namespace CFMP7.Ball
open Real
noncomputable section
variable {V : Type} [DecidableEq V] {D : Complex V} {t : Tet V} {p : V → V3} {R : Frames}

def Run (D : Complex V) (v : Tet V) : Prop :=
  ∃ (f : Split V) (B : Flow.Batch V), Flow.SeedOK D v f ∧ Flow.Process D v f B ∧
    Flow.Frozen D v B ∧ ∃ (b c : Fin 4 → Bool) (vs : List V), vs.Nodup ∧
      vs.toFinset = Flow.support B.mid B.w \ old f ∧
      Flow.Trace (Flow.through B.mid B.w) (Flow.doubleSeed b c) vs

theorem routing_of_run (h : ∀ a : Pair, Inside D t a.1 → Run D (axes t a)) :
    Routing D t := by
  intro a hi
  obtain ⟨_,_,hs,hp,hf,_,_,_,hn,he,ht⟩ := h a hi
  obtain ⟨g,hg,hb,_⟩ := Flow.routed_of_process hs hp hf hn he ht
  exact ⟨g,hg,hb⟩

def ContactData (D : Complex V) (t : Tet V) (p : V → V3) (R : Frames) (a : Pair) : Prop :=
  let v := axes t a
  let d := width p R a
  ∃ (H : ℝ) (gap : Fin 4 → ℝ) (m : V → ℝ), 0 < H ∧ cosh H = X p (v 0) (v 1) ∧
    Annulus.Contacts D v (transformed p R a) d m H gap ∧
    (∑ k, gap k) = 2*H-d (v 2)-d (v 3) ∧
    (∀ k, active D v k = false → gap k = 0) ∧
    ∀ f, Valid D v f →
      Annulus.packed (inserted f) d (d ∘ f.x) (d ∘ f.y) H (d (v 2)) (d (v 3))

theorem projection_of_contacts (ht : t ∈ D.blocks)
    (h : ∀ a : Pair, Inside D t a.1 → ContactData D t p R a) : Projection D t p R := by
  intro a hi f hv
  obtain ⟨H,gap,m,hH,hx,hc,hg,hz,hp⟩ := h a hi
  exact ⟨H,gap,hH,hx,hg,hz,hp f hv,
    fun k _ => Annulus.per_branch hv (Winding.axes_inj (D.simple _ ht) a) hc k⟩

def Single (D : Complex V) (p : V → V3) (x y : V) : Prop :=
  ∃ (H : ℝ) (N : ℕ) (w : Fin N → ℝ) (mid : Fin N → List V)
      (start : Finset V) (vs : List V) (d : V → ℝ),
    0 ≤ H ∧ cosh H = X p x y ∧
    (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
    start.card = 7 ∧ (∀ i ∈ start, Flow.through mid w i = 1/7) ∧
    Flow.Trace (Flow.through mid w) Flow.singleSeed vs ∧
    vs.Nodup ∧ Disjoint start vs.toFinset ∧
    start ∪ vs.toFinset = Flow.support mid w ∧
    (∀ k, 0 < w k → (x :: (mid k ++ [y])).IsChain (rim D)) ∧
    (∀ k, 0 < w k → H ≤ ∑ i ∈ start ∪ vs.toFinset, ((mid k).count i : ℝ)*d i) ∧
    (∑ i ∈ start ∪ vs.toFinset, Annulus.B (d i)) ≤ H

theorem upper_of_single {x y : V} (h : Single D p x y) :
    ∃ H, 0 ≤ H ∧ cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4 := by
  obtain ⟨H,_,_,_,_,_,_,hh,hx,hw,hm,hs,hi,tr,hn,hd,_,_,ho,hp⟩ := h
  exact ⟨H,hh,hx,Annulus.single_length hw hm ho hp (Flow.single_of_trace hs hi tr hn hd)⟩

def Sources (D : Complex V) (p : V → V3) : Prop :=
  (∀ x y, inner D x y → Single D p x y) ∧
  ∀ t ∈ D.blocks, ∃ R : Frames, Concentric D t p R ∧
    (A p t ≤ 0 → Nonempty (Winding.BallMovie D t p R)) ∧
    (∀ a : Pair, Inside D t a.1 → Run D (axes t a)) ∧
    ∀ a : Pair, Inside D t a.1 → ContactData D t p R a

def SourceTheorem : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Complex V), Qualified D →
    ∀ p : V → V3, Representative D p → Sources D p


def Controlled (D : Complex V) (p : V → V3) : Prop :=
  Representative D p ∧ (∀ t ∈ D.blocks, 0 < A p t ∧ 1/3000 < A p t ^ 2) ∧
  ∀ x y, inner D x y → ∃ H, 0 ≤ H ∧ cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4

theorem controlled_of_sources (hp : Representative D p) (h : Sources D p) : Controlled D p := by
  have up := fun x y hi => upper_of_single (h.1 x y hi)
  have hu (x y) (hi : inner D x y) : X p x y ≤ 32 := by
    obtain ⟨H,h0,hx,_,h4⟩ := up x y hi
    rw [← hx]
    exact (Gram.cosh_upper h0 h4.le).le
  refine ⟨hp,?_,up⟩
  intro t ht
  obtain ⟨R,hc,hw,hr,hd⟩ := h.2 t ht
  have rout := routing_of_run hr
  have proj := projection_of_contacts ht hd
  exact ⟨Winding.positive_of_movie ht hw rout proj,
    bound_of_short hp ht hc hu (short_axis rout proj)⟩

theorem controlled_ball [Fintype V] (pack : Packing) (source : SourceTheorem) (hq : Qualified D) :
    ∃ p, Controlled D p := by
  obtain ⟨p,hp⟩ := pack V D hq
  exact ⟨p,controlled_of_sources hp (source V D hq p hp)⟩

end
end CFMP7.Ball
