import Lean_Code.Foundations.Descent.WallStepMap

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Spec Real Set LogDisk

variable {I : Type} {K : Set H} {n : I → V4} {L M : ℝ}

theorem Walls.relabel (walls : Walls K n) (perm : Equiv.Perm I) : Walls K (n ∘ perm) := by
  refine ⟨walls.closed,walls.inside,fun _ => walls.unit _,?_,
    fun _ _ ne => walls.disjoint (perm.injective.ne ne),fun _ => walls.out _⟩
  rw [walls.boundary]
  exact (perm.surjective.iUnion_comp (fun i => plane (n i))).symm

structure Marked (L M : ℝ) (c : I → ℂ) (r : I → ℝ) (b : I → ℂ) (s : I → ℝ)
    extends Transport L M c r b s where
  holes : ∀ i, toTransport.Matches i i
  rim_mem : ∀ i, Metric.sphere (c i) (r i) ⊆ Residue L c r

namespace Marked
variable {c b : I → ℂ} {r s : I → ℝ} (tr : Marked L M c r b s)
open scoped Classical

def map (z : ℂ) : ℂ := if hz : z ∈ Residue L c r then (tr.move ⟨z,hz⟩).val else 0

theorem map_eq {z : ℂ} (hz : z ∈ Residue L c r) : tr.map z = (tr.move ⟨z,hz⟩).val :=
  dif_pos hz

theorem continuous : ContinuousOn tr.map (Residue L c r) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have eq : (Residue L c r).restrict tr.map = fun z => (tr.move z).val :=
    funext fun z => tr.map_eq z.property
  rw [eq]
  exact continuous_subtype_val.comp tr.move.continuous

theorem image : MapsTo tr.map (Residue L c r) (Residue M b s) := by
  intro z hz
  rw [tr.map_eq hz]
  exact (tr.move ⟨z,hz⟩).property

theorem sides (z : ℂ) (hz : z ∈ Residue L c r) :
    (‖z‖ = 1 → ‖tr.map z‖ = 1) ∧ (‖z‖ = exp L → ‖tr.map z‖ = exp M) := by
  rw [tr.map_eq hz]
  exact ⟨(tr.ends ⟨z,hz⟩).1.mp,(tr.ends ⟨z,hz⟩).2.mp⟩

theorem circles (i : I) : MapsTo tr.map (Metric.sphere (c i) (r i)) (Metric.sphere (b i) (s i)) := by
  intro z hz
  have includeZ := tr.rim_mem i hz
  rw [tr.map_eq includeZ]
  exact (tr.holes i ⟨z,includeZ⟩).mp hz

end Marked

theorem Marked.rigid [Countable I] {c b : I → ℂ} {r s : I → ℝ}
    (tr : Marked L M c r b s) {u v : I → ℝ → ℝ}
    (image : ∀ i, Image (ratio c r i) (ratio b s i) (u i) (v i))
    (total : HasSum (fun i => flux (ratio c r i) (u i) (v i)) (2*π*(M-L))) :
    M = L := tr.source.rigid tr.target image total

theorem pair_product {p : Fin 2 → I} {perm : Equiv.Perm I} (src : Chart K n p)
    (dst : Chart K (n ∘ perm) p) (tr : Marked src.height dst.height src.center src.rad dst.center dst.rad)
    {u v : Other p → ℝ → ℝ}
    (image : ∀ i, Image (ratio src.center src.rad i) (ratio dst.center dst.rad i) (u i) (v i))
    (total : HasSum (fun i => flux (ratio src.center src.rad i) (u i) (v i)) (2*π*(dst.height-src.height))) :
    lorentz (n (perm (p 1))) (n (perm (p 0))) = lorentz (n (p 1)) (n (p 0)) := by
  letI := src.countable
  have eq := dst.product
  rw [tr.rigid image total,src.product,neg_inj] at eq
  exact eq.symm

end CFMP7.Descent.Rigidity.WallStep

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Descent.Rigidity.WallStep Realization Hyperbolic

variable {T U E Γ I : Type} [Fintype T] {P : Realization.Pairing T}
    {m : Lifts P U E Γ} {l : E → ℝ} {K : Set H} {n : I → V4} {p : Fin 2 → I} {e : E}

theorem ReadsPair.height (hl : m.LimitData l) (hp : m.ReadsPair l n e p) (chart : Chart K n p) :
    chart.height = l e := by
  have eq := chart.product
  rw [hp.product,neg_neg,Limits.X] at eq
  exact (invCosh_cosh chart.pos.le).symm.trans
    ((congrArg invCosh eq).trans (invCosh_cosh (hl.1 e).1.le))

theorem ReadsPair.chart (hl : m.LimitData l) (hp : m.ReadsPair l n e p) (walls : Walls K n) :
    Nonempty (Chart K n p) := by
  have sep : lorentz (n (p 1)) (n (p 0)) < -1 := by rw [hp.product]; linarith [hl.2.1 e]
  obtain ⟨axis⟩ := walls.axis sep
  exact ⟨⟨axis,walls⟩⟩

variable [Nonempty T]

theorem PairDevelopment.transports (h : m.PairDevelopment l) (h7 : Seven P) (hl : m.LimitData l)
    (a : Γ) (e : E) : ∃ (I J : Type) (_ : Countable I) (_ : Countable J)
      (c : I → ℂ) (r : I → ℝ) (b : J → ℂ) (s : J → ℝ),
      Nonempty (Transport (l e) (l (m.act a e)) c r b s) := by
  obtain ⟨d,K,f,L,I,n,p,q,hd,cl,conv,inside,hn,fr,dis,out,cov,onto,hL,hb,hp,hq,eq⟩ := h a e
  have walls : Walls K n := ⟨cl,inside,hn,fr,dis,out⟩
  have null := null_of_lifted h7 hl conv hn walls.inc out dis cov
  obtain ⟨src⟩ := hp.chart hl walls
  obtain ⟨dst⟩ := hq.chart hl walls
  obtain ⟨tr,_⟩ := src.transport dst hd conv null onto hL hb eq
  refine ⟨_,_,src.countable,dst.countable,src.center,src.rad,dst.center,dst.rad,?_⟩
  rw [← hp.height hl src,← hq.height hl dst]
  exact ⟨tr⟩

theorem marked_of_planes (h7 : Seven P) (hl : m.LimitData l) (walls : Walls K n)
    (conv : Convex ℝ (klein '' K)) (cov : m.Covers l K n)
    {d : H → H → ℝ} (hd : Distance d) {f : H → H} {L : ℝ} (onto : f '' K = K)
    (hL : 1 ≤ L) (hb : LipschitzBounds d K f L) {perm : Equiv.Perm I}
    (planes : ∀ i, f '' plane (n i) = plane (n (perm i))) {a : Γ}
    (hp : m.ReadsPair l n e p) (hq : m.ReadsPair l (n ∘ perm) (m.act a e) p) :
    Countable (Other p) ∧ ∃ (c : Other p → ℂ) (r : Other p → ℝ) (b : Other p → ℂ) (s : Other p → ℝ),
      Nonempty (Marked (l e) (l (m.act a e)) c r b s) := by
  have null := null_of_lifted h7 hl conv walls.unit walls.inc walls.out walls.disjoint cov
  obtain ⟨src⟩ := hp.chart hl walls
  obtain ⟨dst⟩ := hq.chart hl (walls.relabel perm)
  obtain ⟨tr,mark⟩ := src.transport dst hd conv null onto hL hb (fun _ => planes _)
  refine ⟨src.countable,src.center,src.rad,dst.center,dst.rad,?_⟩
  rw [← hp.height hl src,← hq.height hl dst]
  exact ⟨⟨tr,fun i => mark i i (planes i.val),
    fun i z hz => src.circle z i.val ((src.rim z i).mp (Metric.mem_sphere.mp hz))⟩⟩

end CFMP7.Assembly.Lifts
