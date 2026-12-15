import Lean_Code.Proofs.Quant.ReserveGeometry

/-! On all actual solutions the cosine of an opposite length is
controlled by the four adjacent cosines. -/
noncomputable section
namespace CFMPA.Quant
open CFMP7 CFMP7.Assembly CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Ball Real Filter
open scoped Classical Topology
attribute [local instance] Stage.finite Stage.live

variable {V T E U Γ : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

def Average (z : Fin 6 → ℝ) : Prop :=
  z 5 ≤ 1 + 4.9*((z 1 + z 2 + z 3 + z 4)/4)^2

def AllAverage (D : Ball.Complex V) (p : V → V3) : Prop :=
  ∀ t ∈ D.blocks, ∀ σ : Fin 4 → Fin 4, Function.Injective σ → Average (sixAt p (t ∘ σ))

theorem average_on_stage (src : Stage Q) (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    {p : src.V → V3} (hp : Representative src.ball p) : AllAverage src.ball p := by
  intro t ht σ inj
  let v : Tet src.V := t ∘ σ
  have iv : Function.Injective v := (src.ball.simple t ht).comp inj
  have mem (i : Fin 4) : v i ∈ Set.range t := ⟨_,rfl⟩
  have h23 : v 2 ≠ v 3 := iv.ne (by decide)
  change X p (v 2) (v 3) ≤ 1+4.9*((X p (v 0) (v 2) + X p (v 0) (v 3) +
    X p (v 1) (v 2) + X p (v 1) (v 3))/4)^2
  by_cases rim' : rim src.ball (v 2) (v 3)
  · have eq := hp.2.1 _ _ h23
    rw [if_pos rim'] at eq
    rw [eq]
    exact le_add_of_nonneg_right (by positivity)
  have inc : contains t (v 2) (v 3) := ⟨mem _,mem _⟩
  have hi : inner src.ball (v 2) (v 3) := ⟨h23,⟨t,ht,inc⟩,rim'⟩
  have ha : face src.ball (v 2) (v 3) (v 0) :=
    ⟨h23,iv.ne (by decide),iv.ne (by decide),t,ht,inc,mem _⟩
  have hb : face src.ball (v 2) (v 3) (v 1) :=
    ⟨h23,iv.ne (by decide),iv.ne (by decide),t,ht,inc,mem _⟩
  let w : Fin 4 → Fin 4 := ![2,3,0,1]
  have hw : Function.Injective w := by
    intro i j hh
    exact (by decide : ∀ i j : Fin 4, (![2,3,0,1] : Fin 4 → Fin 4) i =
      (![2,3,0,1] : Fin 4 → Fin 4) j → i=j) _ _ hh
  exact reserve_gram hp (v ∘ w) (iv.comp hw) hi (Star.reserve src seven rel hi ha hb)

theorem actual_average (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (n : ℕ) (b : T) : ∃ p : ((Actual.tower seven rel).w n b).l.Rep,
      Ball.Controlled ((Actual.tower seven rel).w n b).l.ball p.val ∧
      AllAverage ((Actual.tower seven rel).w n b).l.ball p.val := by
  let src := Actual.raw seven rel n b
  have hc := Actual.controlled src seven rel
  have ho := (src.layout rel).controlled hc
  refine ⟨⟨Actual.points src,ho.1⟩,ho,?_⟩
  intro t ht σ hσ
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  exact average_on_stage src seven rel hc.1 u hu ((src.layout rel).perm u ∘ σ)
    (((src.layout rel).perm u).injective.comp hσ)

open CFMP7.Limits CFMP7.Spec

theorem inLevel_average {s : Level} {p : s.Rep} {l : E → ℝ} {a : Fin 6 → E}
    (h : InLevel s p (Limits.X l ∘ a)) (hp : AllAverage s.ball p.val) (k : Fin 6) :
    Average ((Limits.X l ∘ a) ∘ Slot.perm (Flags.pick k)) := by
  obtain ⟨t,ht,he⟩ := h
  rcases he with he | he
  · rw [he,six_marked]
    exact hp t ht (Slot.order (Flags.pick k)) (Slot.order_bijective (Flags.pick k)).1
  · rw [he,six_flip,six_marked]
    exact hp t ht (Equiv.swap (0 : Fin 4) 1 ∘ Slot.order (Flags.pick k))
      ((Equiv.swap (0 : Fin 4) 1).injective.comp (Slot.order_bijective (Flags.pick k)).1)

theorem limit_average {m : Lifts P U E Γ} (s : m.Exhaustion)
    (p : ∀ n i, (s.level n i).Rep)
    (hc : ∀ n i, AllAverage (s.level n i).ball (p n i).val)
    {l : E → ℝ} {φ : ℕ → ℕ} (hm : StrictMono φ)
    (ht : Tendsto ((fun n => s.lengths n (p n)) ∘ φ) atTop (𝓝 l))
    {d : Spec.Edge P → ℝ} (hd : ∀ e, d (m.proj e) = l e)
    (v : SlotAt T) : Average (localSix P (Limits.X d) v) := by
  obtain ⟨t,k⟩ := v
  obtain ⟨u,rfl⟩ := m.blockOnto t
  have he (j) : Limits.X d (read P (m.block u,j)) = Limits.X l (m.slot u j) := by
    rw [← m.reads]
    exact congrArg Real.cosh (hd _)
  let a := m.slot u ∘ Slot.perm (Flags.pick k)
  have cls : IsClosed {z : E → ℝ | Average (Limits.X z ∘ a)} := by
    unfold Average Limits.X
    exact isClosed_le (by fun_prop) (by fun_prop)
  have h : Average (Limits.X l ∘ a) := by
    apply cls.mem_of_tendsto ht
    filter_upwards [hm.tendsto_atTop.eventually (s.readout u)] with n hn
    obtain ⟨i,hi⟩ := hn (p (φ n))
    exact inLevel_average hi (hc _ i) k
  simpa only [Average,localSix,he,Function.comp_apply,a] using h

variable [Nonempty T]

theorem oriented_average (seven : Seven P) (orient : Orientable P) :
    ∃ d : Spec.Edge P → ℝ, Closed P (Limits.X d) ∧
      ∀ v, Average (localSix P (Limits.X d) v) := by
  obtain ⟨Q,numbering,compat⟩ := orient
  let rel : Relabel P (Glue.pairing Q) := ⟨numbering,compat⟩
  let stages := Actual.tower seven rel
  letI := (canonical Q rel).count
  letI := Marking.countable_edges (canonical Q rel).R
  choose point bound cap using actual_average seven rel
  have compatible := (canonical Q rel).up.stages_of_chosen stages.exhaustion point bound
    stages.sectors_full
  obtain ⟨lengths,limit,subseq,mono,tends⟩ := (canonical Q rel).up.limit_data seven compatible
  have deck := stages.deck_development point seven limit mono tends
    (Actual.shell seven rel) (fun index base cell mem => ((bound index base).2.1 cell mem).1)
  obtain ⟨d,hd,_,hclosed⟩ := deck.closed seven limit
  exact ⟨d,hclosed,limit_average stages.exhaustion point cap mono tends hd⟩

theorem geometry_average (P : Realization.Pairing T) (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (v : SlotAt T) :
    Average (localSix P (cosh ∘ L) v) := by
  have hf := Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h)
  let f := Descent.projection P hf
  obtain ⟨_,cl,_⟩ := g
  obtain ⟨d,hcl,hcap⟩ := oriented_average (Cover.seven P s) (Cover.orientable P)
  have he : (cosh ∘ L) ∘ f.edge = Limits.X d :=
    closed_unique _ ((f.closed_iff (X := cosh ∘ L)).mpr cl) hcl
  obtain ⟨t,i⟩ := v
  obtain ⟨u,rfl⟩ := f.surj t
  have hu := hcap (u,i)
  rw [← he] at hu
  simpa only [Average,localSix,Function.comp_apply,f.reads] using hu

end CFMPA.Quant
