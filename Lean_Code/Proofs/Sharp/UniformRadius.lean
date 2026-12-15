import Lean_Code.Proofs.Sharp.Develop

/-! Compactness gives a single continuation radius, including points
arbitrarily close to the doubling locus. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

variable {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    {r : ℝ} {x : Model} {f : Model → Z}

theorem Good.shrinkAt (h : Good r x f) {y : Model} (hy : y ∈ ball x r) {s : ℝ}
    (hs : s + dist y x ≤ r) : Good s y f := by
  have hr := pos_of_mem_ball hy
  have hy' := h.2 _ hy x (mem_ball_self hr)
  have inc : ball y s ⊆ ball x r := by
    intro z hz
    exact (dist_triangle z y x).trans_lt ((add_lt_add_left (mem_ball.mp hz) _).trans_le hs)
  refine ⟨⟨?_,h.1.injOn.mono inc,?_⟩,fun a ha b hb => h.2 _ (inc ha) _ (inc hb)⟩
  · intro z hz
    rw [mem_ball,h.2 _ (inc hz) _ hy]
    exact hz
  intro b hb
  have hb' : b ∈ ball (f x) r := by
    rw [mem_ball]
    apply (dist_triangle b (f y) (f x)).trans_lt
    rw [hy']
    exact (add_lt_add_left (mem_ball.mp hb) _).trans_le hs
  obtain ⟨a,ha,rfl⟩ := h.1.surjOn hb'
  exact ⟨a,by rw [mem_ball,← h.2 _ ha _ hy]; exact hb,rfl⟩

theorem Good.shrink (h : Good r x f) (hr : 0 < r) {s : ℝ} (hs : s ≤ r) :
    Good s x f :=
  h.shrinkAt (mem_ball_self hr) (by simpa)

theorem Good.continuous {p : Model → Z} (hr : 0 < r) (hp : ∀ x, Good r x p) :
    Continuous p := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨min r ε,lt_min hr hε,?_⟩
  intro y hy
  rw [(hp x).2 _ (lt_min_iff.mp hy).1 _ (mem_ball_self hr)]
  exact (lt_min_iff.mp hy).2

theorem Double.uniform [CompactSpace Z] {bd : Set Y} {i : Y → Z} (h : Double bd i) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Z, ∃ u : Model, ∃ g : Model → Z, Good (4*r) u g ∧ g u = t := by
  choose r x f hr hf he using h.chart
  let U (t : Z) := ball t (r t / 2)
  have ho : ∀ t, IsOpen (U t) := fun _ => isOpen_ball
  have hc : univ ⊆ ⋃ t, U t := fun t _ => mem_iUnion.mpr ⟨t,mem_ball_self (half_pos (hr t))⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover _ ho hc
  rcases S.eq_empty_or_nonempty with h0|hne
  · exact ⟨1,one_pos,fun t => by simpa [h0] using hS (mem_univ t)⟩
  obtain ⟨m,_,hm⟩ := S.exists_min_image r hne
  refine ⟨r m / 8,by have := hr m; positivity,?_⟩
  intro t
  obtain ⟨a,ha,ht⟩ := mem_iUnion₂.mp (hS (mem_univ t))
  have ht' : dist t a < r a / 2 := ht
  obtain ⟨u,hu,hu'⟩ := (hf a).1.surjOn
    (show t ∈ ball (f a (x a)) (r a) by rw [he,mem_ball]; linarith [hr a])
  refine ⟨u,f a,(hf a).shrinkAt hu ?_,hu'⟩
  rw [← (hf a).2 _ hu _ (mem_ball_self (hr a)),hu',he]
  linarith [hm a ha]

end CFMPA.Development
