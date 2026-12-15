import Lean_Code.Foundations.Combinatorics.LinkStrip

/-! A genuine simple chain of sectors gives the chart needed for closing
the final gap. The quotient computation covers the whole axis, including
the two endpoints, even when both link weights vanish. -/
noncomputable section
namespace CFMP7.Combinatorics.Hinge
open Ball
open scoped Classical
variable {V : Type} {t : Tet V} {k : ℕ}

structure Chain (t : Tet V) (k : ℕ) where
  path : Fin (k+2) → V
  inj : Function.Injective path
  left_end : path 0 = t 2
  right_end : path (Fin.last (k+1)) = t 3
  away : ∀ i, path i ≠ t 0 ∧ path i ≠ t 1
  axis : t 0 ≠ t 1

namespace Chain
variable (c : Chain t k)

def seg (i : Fin (k+1)) : Tet V := ![t 0,t 1,c.path i.castSucc,c.path i.succ]

theorem simple (i : Fin (k+1)) : Function.Injective (c.seg i) := by
  intro a b h
  have ha := c.axis
  obtain ⟨hb,hc⟩ := c.away i.castSucc
  obtain ⟨hd,he⟩ := c.away i.succ
  have hf := c.inj.ne (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne)
  fin_cases a <;> fin_cases b <;> simp [seg] at h ⊢ <;> grind

theorem cell_lt {i j : Fin (k+1)} {v w : Δ} (h : i < j)
    (he : strip i v = strip j w) : cell (c.seg i) v = cell (c.seg j) w := by
  obtain ⟨a,b,_⟩ := strip_iff.mp he
  obtain ⟨h0,h1,adj⟩ := strip_lt h he
  have hs : total v = total w := by linarith [normalize v,normalize w]
  unfold total at hs
  have hh : v.val 3 = w.val 2 := by linarith
  funext u
  simp [cell,seg,Fin.sum_univ_four,a,b,h0,h1,hh]
  rcases adj with hj|hz
  · rw [show i.succ = j.castSucc from Fin.ext hj]
  · have hw : w.val 2 = 0 := by unfold total at hz; linarith
    simp [hw]

theorem descends {i j : Fin (k+1)} {v w : Δ}
    (he : strip i v = strip j w) : cell (c.seg i) v = cell (c.seg j) w := by
  rcases lt_trichotomy i j with h|h|h
  · exact c.cell_lt h he
  · subst j
    rw [strip_inj i he]
  · exact (c.cell_lt h he.symm).symm

theorem axis_eq {i j : Fin (k+1)} {v w : Δ}
    (he : cell (c.seg i) v = cell (c.seg j) w) :
    v.val 0 = w.val 0 ∧ v.val 1 = w.val 1 := by
  constructor
  · exact (coord (c.simple i) v 0).symm.trans
      ((congrFun he (t 0)).trans (coord (c.simple j) w 0))
  · exact (coord (c.simple i) v 1).symm.trans
      ((congrFun he (t 1)).trans (coord (c.simple j) w 1))

variable [Fintype V]

def height (u : V) : ℝ :=
  if u = t 0 ∨ u = t 1 then 0 else (Function.invFun c.path u).val

omit [Fintype V] in
theorem h_path (i : Fin (k+2)) : c.height (c.path i) = i.val := by
  simp [height, (c.away i).1, (c.away i).2, Function.leftInverse_invFun c.inj i]

theorem flux (i : Fin (k+1)) (v : Δ) :
    ∑ u, cell (c.seg i) v u * c.height u = i.val * total v + v.val 3 := by
  simp only [cell,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Fin.sum_univ_four]
  have h0 : c.height (t 0) = 0 := by simp [height]
  have h1 : c.height (t 1) = 0 := by simp [height]
  simp [seg,h0,h1,c.h_path,total]
  ring

theorem strip_ker {i j : Fin (k+1)} {v w : Δ} :
    strip i v = strip j w ↔ cell (c.seg i) v = cell (c.seg j) w := by
  refine ⟨c.descends,fun he => strip_iff.mpr ⟨(c.axis_eq he).1,(c.axis_eq he).2,?_⟩⟩
  rw [← c.flux,← c.flux,he]

def project (u : Fin (k+1) × Δ) := strip u.1 u.2

omit [Fintype V] in
theorem project_onto (k : ℕ) : Function.Surjective (project (k := k)) := by
  intro v
  obtain ⟨i,w,he⟩ := strip_onto k v
  exact ⟨⟨i,w⟩,he⟩

def spread (u : Fin (k+1) × Δ) := cell (c.seg u.1) u.2
def chart (v : Δ) := c.spread (Function.surjInv (project_onto k) v)

omit [Fintype V] in
theorem chart_project (u : Fin (k+1) × Δ) : c.chart (project u) = c.spread u :=
  c.descends (Function.surjInv_eq (project_onto k) (project u))

theorem chart_inj : Function.Injective c.chart := by
  intro v w h
  obtain ⟨p,rfl⟩ := project_onto k v
  obtain ⟨q,rfl⟩ := project_onto k w
  rw [c.chart_project,c.chart_project] at h
  exact c.strip_ker.mpr h

omit [Fintype V] in
theorem chart_cont : Continuous c.chart := by
  have hc : Continuous (project (k := k)) := by
    exact continuous_prod_of_discrete_left.mpr strip_cont
  have hq := IsQuotientMap.of_surjective_continuous (project_onto k) hc
  rw [hq.continuous_iff,show c.chart ∘ project = c.spread from funext c.chart_project]
  exact continuous_prod_of_discrete_left.mpr (fun i => cell_cont (c.seg i))


omit [Fintype V] in
theorem chart_ends (w : Δ) (hn : n w = 0) : c.chart w = cell t w := by
  rcases min_choice (w.val 2) (w.val 3) with h|h
  · have h2 := h.symm.trans hn
    have e : project (Fin.last k,w) = w := by
      refine slide_eq rfl rfl ?_
      change weight (Fin.last k) w = _
      rw [weight,Fin.val_last,total,h2,zero_add]
      apply (div_eq_iff (by positivity : (k + 1 : ℝ) ≠ 0)).mpr
      ring
    have hh := c.chart_project (Fin.last k,w)
    rw [e] at hh
    rw [hh]
    funext u
    simp [spread,cell,seg,Fin.sum_univ_four,h2,show (Fin.last k).succ = Fin.last (k+1) by rfl,
      c.right_end]
  · have h3 := h.symm.trans hn
    have e : project ((0 : Fin (k+1)),w) = w := by
      refine slide_eq rfl rfl ?_
      change weight (0 : Fin (k+1)) w = _
      simp [weight,h3]
    have hh := c.chart_project (0,w)
    rw [e] at hh
    rw [hh]
    funext u
    simp [spread,cell,seg,Fin.sum_univ_four,h3,c.left_end]

variable {D E : Ball.Complex V}

def fan (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i)) : Fan D t where
  chart := c.chart
  cont := c.chart_cont
  inj := c.chart_inj
  axis w := by
    obtain ⟨p,rfl⟩ := project_onto k w
    rw [c.chart_project]
    exact ⟨coord (c.simple p.1) p.2 0,coord (c.simple p.1) p.2 1⟩
  ends := c.chart_ends
  mem w := by
    obtain ⟨p,rfl⟩ := project_onto k w
    obtain ⟨s,hs,he⟩ := chain p.1
    rw [c.chart_project]
    refine ⟨cell_nonneg _,?_,s,hs,?_⟩
    · unfold spread cell
      rw [Finset.sum_comm]
      simpa using p.2.property.2
    · intro u hu
      rw [he]
      exact Classical.byContradiction fun hn => hu (zero_off _ _ hn)
  fills v hv h0 h1 := by
    obtain ⟨hn,hs,s,hm,hv'⟩ := hv
    obtain ⟨i,hi⟩ := allSeg s hm ⟨hv' _ h0,hv' _ h1⟩
    rw [hi] at hv'
    obtain ⟨w,hw⟩ := in_cell (c.simple i) hn hs hv'
    exact ⟨project (i,w),(c.chart_project (i,w)).trans hw⟩

theorem preserves_ball (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
    (hb : E.blocks = insert t D.blocks)
    (ball : Nonempty (↥(Ball.body D) ≃ₜ ↥(Metric.closedBall (0 : V3) 1))) :
    Nonempty (↥(Ball.body E) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) :=
  (c.fan chain allSeg).preserves_ball fresh hb ball

end Chain
end CFMP7.Combinatorics.Hinge

