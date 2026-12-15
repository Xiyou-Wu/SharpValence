import Lean_Code.Foundations.Descent.FluxStep

namespace CFMP7.Descent.LogDisk
open MeasureTheory Real Set
open scoped Classical
noncomputable section

def halfArc := Icc (-(π/2)) (π/2)

def chord (p f : ℝ → ℝ) (t : ℝ) :=
  if t ∈ p '' halfArc then
    let a := Function.invFunOn p halfArc t
    f a - f (π-a)
  else 0

structure Sweep (p g : ℝ → ℝ) : Prop where
  tangent : ∀ a, HasDerivAt p (g a) a
  cont : Continuous g
  pos : ∀ a ∈ Ioo (-(π/2)) (π/2), 0 < g a
  flip : ∀ a, g (π-a) = -g a
  period : Function.Periodic g (2*π)

variable {p f g : ℝ → ℝ} {a b : ℝ}

theorem Sweep.continuous (h : Sweep p g) : Continuous p :=
  continuous_iff_continuousAt.mpr fun a => (h.tangent a).continuousAt

theorem Sweep.strict (h : Sweep p g) : StrictMonoOn p halfArc := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(h.tangent x).deriv]
  exact h.pos _ hx

theorem Sweep.range (h : Sweep p g) : p '' halfArc = Icc (p (-(π/2))) (p (π/2)) :=
  h.continuous.continuousOn.image_Icc_of_monotoneOn (by linarith [pi_pos]) h.strict.monotoneOn

theorem Sweep.value (h : Sweep p g) (f : ℝ → ℝ) (ha : a ∈ halfArc) :
    chord p f (p a) = f a - f (π-a) := by
  unfold chord
  rw [if_pos (mem_image_of_mem p ha)]
  simp only [h.strict.injOn.leftInvOn_invFunOn ha]

theorem Sweep.zero (h : Sweep p g) (hp : Function.Periodic f (2*π))
    (ha : a ∉ Ioo (p (-(π/2))) (p (π/2))) : chord p f a = 0 := by
  by_cases he : a ∈ p '' halfArc
  · rw [h.range] at he
    have hl : -(π/2) ≤ π/2 := by linarith [pi_pos]
    rcases he.1.eq_or_lt with eq|lt
    · rw [← eq,h.value f (left_mem_Icc.mpr hl),show π - -(π/2) = -(π/2)+2*π by ring,
        hp,sub_self]
    have eq := he.2.eq_of_not_lt fun hh => ha ⟨lt,hh⟩
    rw [eq,h.value f (right_mem_Icc.mpr hl),show π-π/2 = π/2 by ring,sub_self]
  simp [chord,he]

theorem Sweep.chord_cont (h : Sweep p g) (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) : Continuous (chord p f) := by
  rw [continuous_iff_isClosed]
  intro S hS
  let k (x : ℝ) := f x - f (π-x)
  have hk : Continuous k := by unfold k; fun_prop
  have hc : IsClosed (p '' (halfArc ∩ k ⁻¹' S)) :=
    ((isCompact_Icc.inter_right (hS.preimage hk)).image h.continuous).isClosed
  have sub : p '' (halfArc ∩ k ⁻¹' S) ⊆ chord p f ⁻¹' S := by
    rintro _ ⟨x,⟨hx,hk⟩,rfl⟩
    rw [mem_preimage,h.value f hx]
    exact hk
  have back (t) (ht : t ∈ chord p f ⁻¹' S) (hm : t ∈ p '' halfArc) :
      t ∈ p '' (halfArc ∩ k ⁻¹' S) := by
    obtain ⟨x,hx,rfl⟩ := hm
    rw [mem_preimage,h.value f hx] at ht
    exact ⟨x,⟨hx,ht⟩,rfl⟩
  by_cases hz : 0 ∈ S
  · have eq : chord p f ⁻¹' S = p '' (halfArc ∩ k ⁻¹' S) ∪
        (Ioo (p (-(π/2))) (p (π/2)))ᶜ := by
      refine Subset.antisymm (fun t ht => ?_) (union_subset sub (fun t ht => ?_))
      · by_cases hm : t ∈ Ioo (p (-(π/2))) (p (π/2))
        · exact Or.inl (back t ht (h.range.symm ▸ Ioo_subset_Icc_self hm))
        exact Or.inr hm
      rw [mem_preimage,h.zero hp ht]
      exact hz
    rw [eq]
    exact hc.union isOpen_Ioo.isClosed_compl
  have eq : chord p f ⁻¹' S = p '' (halfArc ∩ k ⁻¹' S) := by
    refine Subset.antisymm (fun t ht => back t ht ?_) sub
    by_contra hm
    rw [mem_preimage,chord,if_neg hm] at ht
    exact hz ht
  rwa [eq]

private theorem integrate_substitution (h : Sweep p g) (hf : Continuous f) :
    (∫ t in p a..p b, f t) = ∫ x in a..b, f (p x) * g x := by
  let prim (y : ℝ) := ∫ t in p a..y, f t
  have hd (x : ℝ) (_ : x ∈ uIcc a b) :
      HasDerivAt (prim ∘ p) (f (p x) * g x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).comp x (h.tangent x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hf.comp h.continuous).mul h.cont).intervalIntegrable _ _)]
  simp [prim]

theorem Sweep.chord_integral (h : Sweep p g) (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (hl : a ≤ p (-(π/2))) (hr : p (π/2) ≤ b) :
    (∫ t in a..b, chord p f t) = ∫ x in (0:ℝ)..2*π, g x * f x := by
  have hc := h.chord_cont hf hp
  have outside {l r : ℝ} (hh : l ≤ r) (hn : Disjoint (Icc l r)
      (Ioo (p (-(π/2))) (p (π/2)))) : (∫ t in l..r, chord p f t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := l) (b := r) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    exact fun _ ht => h.zero hp (Set.disjoint_left.mp hn ht)
  have el := outside hl (Set.disjoint_left.mpr fun _ ht ht' => ht'.1.not_ge ht.2)
  have er := outside hr (Set.disjoint_left.mpr fun _ ht ht' => ht'.2.not_ge ht.1)
  let F (x : ℝ) := g x * f x
  have ci : Continuous F := h.cont.mul hf
  have per : Function.Periodic F (2*π) := fun x => by unfold F; rw [hp,h.period]
  have shift := per.intervalIntegral_add_eq 0 (-(π/2))
  rw [zero_add,show -(π/2)+2*π = π - -(π/2) by ring] at shift
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a (p (-(π/2))))
    (hc.intervalIntegrable _ b),el,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (p (π/2)))
      (hc.intervalIntegrable _ b),er,add_zero,integrate_substitution h hc,shift,
    ← intervalIntegral.integral_add_adjacent_intervals (ci.intervalIntegrable _ (π/2))
      (ci.intervalIntegrable _ _)]
  have reflect := intervalIntegral.integral_comp_sub_left (a := -(π/2)) (b := π/2) F π
  rw [show π-π/2 = π/2 by ring] at reflect
  rw [← reflect,← intervalIntegral.integral_add (ci.intervalIntegrable _ _)
    ((show Continuous (fun x => F (π-x)) by fun_prop).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2)]
  intro x hx
  dsimp only [F]
  rw [h.value f hx,h.flip]
  ring

theorem Sweep.chord_bound {C B : ℝ} (h : Sweep p g) (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (hl : a ≤ p (-(π/2))) (hr : p (π/2) ≤ b)
    (hw : p (π/2) - p (-(π/2)) ≤ B) (hb : ∀ x y, |f x - f y| ≤ C) :
    (∫ t in Ioc a b, ‖chord p f t‖) ≤ B * C := by
  have hlr := h.strict.monotoneOn (left_mem_Icc.mpr (by linarith [pi_pos] : -(π/2) ≤ π/2))
    (right_mem_Icc.mpr (by linarith [pi_pos])) (by linarith [pi_pos])
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc hl hr)
    (fun t ht => by rw [h.zero hp (fun hm => ht.2 (Ioo_subset_Ioc_self hm)),norm_zero])]
  calc
    _ ≤ ∫ _ in Ioc (p (-(π/2))) (p (π/2)), C := by
      apply setIntegral_mono_on ((h.chord_cont hf hp).norm.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (integrableOn_const (by simp)) measurableSet_Ioc
      intro t ht
      obtain ⟨x,hx,rfl⟩ := h.range.symm ▸ Ioc_subset_Icc_self ht
      rw [h.value f hx,Real.norm_eq_abs]
      exact hb _ _
    _ ≤ _ := by
      rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlr),smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hw ((abs_nonneg _).trans (hb 0 0))

def roll (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := f (toIocMod two_pi_pos a t)

theorem roll_period (a : ℝ) (f : ℝ → ℝ) : Function.Periodic (roll a f) (2*π) :=
  fun t => by rw [roll,roll,toIocMod_add_right]

theorem roll_integrable (a : ℝ) (hf : Continuous f) : IntegrableOn (roll a f) (Ioc 0 (2*π)) := by
  have hi : IntervalIntegrable (roll a f) volume a (a+2*π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])]
    refine (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro t ht
    rw [roll,(toIocMod_eq_self two_pi_pos).mpr ht]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    ((roll_period a f).intervalIntegrable two_pi_pos (by finiteness) hi _ _)

theorem roll_integral (a : ℝ) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..2*π, roll a f t) = ∫ t in a..a+2*π, f t := by
  have he := (roll_period a f).intervalIntegral_add_eq 0 a
  rw [zero_add] at he
  rw [he,intervalIntegral.integral_of_le (by linarith [pi_pos] : a ≤ a+2*π),
    intervalIntegral.integral_of_le (by linarith [pi_pos] : a ≤ a+2*π)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  rw [roll,(toIocMod_eq_self two_pi_pos).mpr ht]

end
end CFMP7.Descent.LogDisk
