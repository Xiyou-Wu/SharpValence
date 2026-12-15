import Lean_Code.Proofs.Quant.Routes
import Lean_Code.Proofs.Quant.Dihedral

/-! R2 Theorem 1.3, upper length estimate for all valences ≥7.
The cardinality in the finite trace is tied to the actual edge fibre by
injectivity of the ordered blocks of a full marked window. -/
noncomputable section
namespace CFMPA.Quant
open CFMP7 CFMP7.Assembly CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Ball CFMP7.Flow CFMP7.Winding Real Filter Finset
open scoped Classical Topology
attribute [local instance] Stage.finite Stage.live

variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

def Strong {V : Type} (D : Ball.Complex V) (p : V → V3) : Prop :=
  ∀ x y, inner D x y → ∀ d : ℕ, 7 ≤ d → d ≤ valence D x y →
    d * Hyperbolic.invCosh (Ball.X p x y) < 25.1

theorem actual_strong (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (n : ℕ) (b : T) : ∃ p : ((Actual.tower seven rel).w n b).l.Rep,
      Ball.Controlled ((Actual.tower seven rel).w n b).l.ball p.val ∧
      Strong ((Actual.tower seven rel).w n b).l.ball p.val := by
  let src := Actual.raw seven rel n b
  have hc := Actual.controlled src seven rel
  have ho := (src.layout rel).controlled hc
  refine ⟨⟨Actual.points src,ho.1⟩,ho,?_⟩
  intro x y hi d hd hsize
  have hi' := (src.layout rel).inner_iff.mp hi
  have hs : d ≤ valence src.ball x y := hsize.trans_eq (src.layout rel).degree_eq
  have r := Star.actual src seven rel hi' hd hs
  obtain ⟨_,C,hx⟩ := single_chart hc.1 ![x,y,x,y] hi'
  change d * Hyperbolic.invCosh (Ball.X (Actual.points src) x y) < _
  change cosh C.H = Ball.X (Actual.points src) x y at hx
  rw [← hx,Hyperbolic.invCosh_cosh C.pos.le]
  exact Star.Routes.bound (v := ![x,y,x,y]) r hd hi'.1 C

open CFMP7.Spec CFMP7.Combinatorics.Marking CFMP7.Combinatorics.Growing

theorem read_degree {rel : Relabel P (Glue.pairing Q)} (g : Growing rel) (e : Growing.E Q) :
    ∀ᶠ n in atTop,
    let W := g.w n (component e)
    (canonical Q rel).up.deg e ≤ valence W.l.ball (W.a (start e)) (W.b (start e)) := by
  filter_upwards [g.full e] with n hn
  let W := g.w n (component e)
  let k := (canonical Q rel).up.deg e
  let t := fun i : Fin k => W.block (upper e i).1.1
  have full : ∀ h, Flags.edge (Component.restricted Q) h = e → h.1.1 ∈ W.seen :=
    fun h hh => (hn h hh).1
  have hinj : Function.Injective t := W.injective_blocks full
  have ht (i : Fin k) : t i ∈ W.l.ball.blocks := W.mem _ (full _ (upper_edge e i))
  have sub : univ.image t ⊆ W.l.ball.blocks.filter
      (fun z => contains z (W.a (start e)) (W.b (start e))) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨ht i,?_⟩
    unfold contains t
    rw [← W.ordered_range full i]
    exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at h
  exact h

theorem strong_limit {rel : Relabel P (Glue.pairing Q)} (seven : Seven P) (g : Growing rel)
    (p : ∀ n i, (g.w n i).l.Rep)
    (hc : ∀ n i, Strong (g.w n i).l.ball (p n i).val)
    {l : Growing.E Q → ℝ} {φ : ℕ → ℕ} (hm : StrictMono φ)
    (ht : Tendsto ((fun n => g.lengths n (p n)) ∘ φ) atTop (𝓝 l))
    {d : Spec.Edge P → ℝ} (hd : ∀ e, d ((canonical Q rel).up.proj e) = l e)
    (e : Spec.Edge P) : degree P e * d e ≤ 25.1 := by
  obtain ⟨z,rfl⟩ := (canonical Q rel).up.onto e
  rw [hd]
  apply le_of_tendsto ((tendsto_pi_nhds.mp ht z).const_mul _)
  filter_upwards [hm.tendsto_atTop.eventually (g.internal z),
    hm.tendsto_atTop.eventually (read_degree g z)] with n hi hs
  exact (hc (φ n) (component z) _ _ hi _ (seven _) hs).le

variable [Nonempty T]

theorem oriented_strong (seven : Seven P) (orient : Orientable P) :
    ∃ d : Spec.Edge P → ℝ, Closed P (Limits.X d) ∧
      (∀ e, 0 < d e ∧ d e ≤ 4) ∧ ∀ e, degree P e * d e ≤ 25.1 := by
  obtain ⟨Q,numbering,compat⟩ := orient
  let rel : Relabel P (Glue.pairing Q) := ⟨numbering,compat⟩
  let stages := Actual.tower seven rel
  letI := (canonical Q rel).count
  letI := Marking.countable_edges (canonical Q rel).R
  choose point bound cap using actual_strong seven rel
  have compatible := (canonical Q rel).up.stages_of_chosen stages.exhaustion point bound
    stages.sectors_full
  obtain ⟨lengths,limit,subseq,mono,tends⟩ := (canonical Q rel).up.limit_data seven compatible
  have deck := stages.deck_development point seven limit mono tends
    (Actual.shell seven rel) (fun index base cell mem => ((bound index base).2.1 cell mem).1)
  obtain ⟨d,hd,hlen,hclosed⟩ := deck.closed seven limit
  exact ⟨d,hclosed,hlen,strong_limit seven stages point cap mono tends hd⟩

theorem length_upper (P : Realization.Pairing T) (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    degree P e * L e ≤ 25.1 := by
  have hf := Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h)
  let f := Descent.projection P hf
  obtain ⟨hl,cl,_⟩ := g
  obtain ⟨d,hcl,hbound,hcap⟩ := oriented_strong (Cover.seven P s) (Cover.orientable P)
  have he : (cosh ∘ L) ∘ f.edge = Limits.X d :=
    closed_unique _ ((f.closed_iff (X := cosh ∘ L)).mpr cl) hcl
  obtain ⟨w,rfl⟩ := f.edge_surj e
  have eq : L (f.edge w) = d w := by
    apply cosh_strictMonoOn.injOn (hl _).le (hbound w).1.le
    exact congrFun he w
  rw [eq]
  change degree P (Cover.proj P w) * d w ≤ _
  rw [← Cover.degree_eq P hf]
  exact hcap _

end CFMPA.Quant
