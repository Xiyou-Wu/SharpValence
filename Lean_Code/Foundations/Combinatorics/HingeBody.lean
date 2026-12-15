import Lean_Code.Foundations.Combinatorics.Hinge

/-! The two-face shelling criterion for actual complexes. The chart of
the earlier fan is indexed by the two axis coordinates and two link
coordinates, with the original endpoint labels on the two end faces. -/
noncomputable section
namespace CFMP7.Combinatorics.Hinge
open Ball Finset
open scoped Classical
variable {V : Type} {t : Tet V}

def cell (t : Tet V) (w : Δ) (i : V) := ∑ j, if t j = i then w.val j else 0

theorem coord (ht : Function.Injective t) (w : Δ) (i : Fin 4) :
    cell t w (t i) = w.val i := by
  simp [cell,ht.eq_iff]

theorem cell_inj (ht : Function.Injective t) : Function.Injective (cell t) := by
  intro v w h
  apply Subtype.ext
  funext i
  rw [← coord ht v i,← coord ht w i,h]

theorem cell_cont (t : Tet V) : Continuous (cell t) := by
  apply continuous_pi
  intro i
  unfold cell
  apply continuous_finset_sum
  intro j _
  by_cases h : t j = i
  · simp only [if_pos h]; exact cont_coord j
  · simp only [if_neg h]; exact continuous_const

theorem zero_off (w : Δ) (i : V) (hi : i ∉ Set.range t) : cell t w i = 0 := by
  unfold cell
  exact sum_eq_zero fun j _ => if_neg (fun h => hi ⟨j,h⟩)

theorem cell_nonneg (w : Δ) (i : V) : 0 ≤ cell t w i :=
  sum_nonneg (fun j _ => by split <;> first | exact w.property.1 _ | exact le_rfl)

variable [Fintype V] {D E : Ball.Complex V}

theorem cell_mem (ht : t ∈ D.blocks) (w : Δ) : cell t w ∈ body D := by
  refine ⟨cell_nonneg w,?_,t,ht,fun i hi => Classical.byContradiction fun hn => hi (zero_off w i hn)⟩
  unfold cell
  rw [sum_comm]
  simpa using w.property.2

theorem in_cell (ht : Function.Injective t) {v : V → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = 1) (hm : ∀ i, v i ≠ 0 → i ∈ Set.range t) :
    v ∈ Set.range (cell t) := by
  have he : ∑ j, v (t j) = 1 := by
    rw [← sum_image ht.injOn,← hs]
    exact sum_subset (subset_univ _) fun i _ hi => Classical.byContradiction fun hn =>
      hi (mem_image.mpr ((hm i hn).imp fun j h => ⟨mem_univ _,h⟩))
  let w : Δ := ⟨v ∘ t,fun j => hv _,he⟩
  refine ⟨w,?_⟩
  funext i
  by_cases hi : i ∈ Set.range t
  · obtain ⟨j,rfl⟩ := hi
    exact coord ht _ j
  · rw [zero_off _ _ hi]
    exact (Classical.byContradiction fun hn => hi (hm _ hn)).symm

def restSet (D : Ball.Complex V) (t : Tet V) : Set (V → ℝ) :=
  body D ∩ {v | v (t 0) = 0 ∨ v (t 1) = 0}

structure Fan (D : Ball.Complex V) (t : Tet V) where
  chart : Δ → V → ℝ
  cont : Continuous chart
  inj : Function.Injective chart
  axis : ∀ w, chart w (t 0) = w.val 0 ∧ chart w (t 1) = w.val 1
  ends : ∀ w, n w = 0 → chart w = cell t w
  mem : ∀ w, chart w ∈ body D
  fills : ∀ v ∈ body D, v (t 0) ≠ 0 → v (t 1) ≠ 0 → v ∈ Set.range chart

theorem Fan.body (f : Fan D t) :
    Ball.body D = restSet D t ∪ Set.range f.chart := by
  ext v
  constructor
  · intro hv
    by_cases h : v (t 0) = 0 ∨ v (t 1) = 0
    · exact Or.inl ⟨hv,h⟩
    · exact Or.inr (f.fills v hv (not_or.mp h).1 (not_or.mp h).2)
  · rintro (h|⟨w,rfl⟩)
    · exact h.1
    · exact f.mem w

theorem body_insert (hb : E.blocks = insert t D.blocks) :
    body E = body D ∪ Set.range (cell t) := by
  have ht : t ∈ E.blocks := by rw [hb]; simp
  ext v
  constructor
  · rintro ⟨hv,hs,u,hu,hm⟩
    rw [hb,mem_insert] at hu
    rcases hu with rfl|hu
    · exact Or.inr (in_cell (E.simple _ ht) hv hs hm)
    · exact Or.inl ⟨hv,hs,u,hu,hm⟩
  · rintro (⟨hv,hs,u,hu,hm⟩|⟨w,rfl⟩)
    · exact ⟨hv,hs,u,hb.symm ▸ mem_insert_of_mem hu,hm⟩
    · exact cell_mem ht w


theorem Fan.patch (f : Fan D t) (ht : Function.Injective t)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3)) :
    Patch (restSet D t) f.chart (cell t) := by
  have hn (w : Δ) (hw : cell t w ∈ Ball.body D) : n w = 0 := by
    refine le_antisymm ?_ (n0 w)
    by_contra! h
    obtain ⟨s,hs,hh⟩ := hw.2.2
    have H := lt_min_iff.mp h
    exact fresh s hs ⟨hh _ (by rw [coord ht]; exact H.1.ne'),
      hh _ (by rw [coord ht]; exact H.2.ne')⟩
  refine ⟨f.inj,cell_inj ht,f.cont,cell_cont t,?_,?_,fun w hw => hn w hw.1⟩
  · intro v w
    constructor
    · intro he
      have hw := hn w (he ▸ f.mem v)
      have ee := f.inj (he.trans (f.ends _ hw).symm)
      exact ⟨ee,ee.symm ▸ hw⟩
    · rintro ⟨rfl,h⟩
      exact f.ends _ h
  · intro v hv
    refine le_antisymm ?_ (m0 v)
    rcases hv.2 with he|he
    · exact (min_le_left _ _).trans ((f.axis v).1.symm.trans he).le
    · exact (min_le_right _ _).trans ((f.axis v).2.symm.trans he).le

theorem Fan.preserves_ball (f : Fan D t)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
    (hb : E.blocks = insert t D.blocks)
    (ball : Nonempty (↥(Ball.body D) ≃ₜ ↥(Metric.closedBall (0 : V3) 1))) :
    Nonempty (↥(Ball.body E) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) := by
  obtain ⟨e⟩ := ball
  have hc : IsCompact (Ball.body D) :=
    isCompact_iff_compactSpace.mpr (e.symm.compactSpace)
  have hr : IsCompact (restSet D t) :=
    hc.inter_right ((isClosed_eq (continuous_apply _) continuous_const).union
      (isClosed_eq (continuous_apply _) continuous_const))
  have hs := (f.patch (E.simple _ (by rw [hb]; simp)) fresh).attach hr
  rw [← f.body,← body_insert hb] at hs
  exact ⟨hs.some.trans e⟩

end CFMP7.Combinatorics.Hinge

