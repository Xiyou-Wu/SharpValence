import Lean_Code.Foundations.Winding.Cross
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen

/-! R1 159–191, 230–267. Real lifts by compactness, including multiple turns. -/
namespace CFMP7.Winding
open Real Filter Topology
open scoped unitInterval

/-- Two continuous representatives of the same angles that agree once agree everywhere. -/
theorem lifted_swap {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {u v : T → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hs : ∀ t, (u t : Angle) = (v t : Angle))
    (t₀ : T) (h0 : u t₀ = v t₀) : u = v := by
  let S := {t | u t = v t}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun t (ht : u t = v t) => ?_
    have h := (hu.sub hv).continuousAt (x := t)
    have hm : u t - v t ∈ Set.Ioo (-π) π := by
      rw [ht, sub_self]
      exact ⟨neg_lt_zero.mpr pi_pos, pi_pos⟩
    filter_upwards [h.eventually (isOpen_Ioo.mem_nhds hm)] with y hy
    have hc : ((u y - v y : ℝ) : Angle) = 0 := by rw [Angle.coe_sub, hs, sub_self]
    have he := Angle.toReal_coe_eq_self_iff.mpr ⟨hy.1, hy.2.le⟩
    rw [hc, Angle.toReal_zero] at he
    exact sub_eq_zero.mp he.symm
  have hc : IsClopen S := ⟨isClosed_eq hu hv, ho⟩
  exact funext fun t => show t ∈ S from (hc.eq_univ ⟨t₀, h0⟩).symm ▸ Set.mem_univ _

theorem fixed_winding {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {L Φ : T → ℝ} (hL : Continuous L) (hΦ : Continuous Φ)
    (hs : ∀ t, (L t : Angle) = (Φ t : Angle)) (t₀ : T)
    {N : ℤ} (h0 : L t₀ = Φ t₀ + 2 * π * N) :
    ∀ t, L t = Φ t + 2 * π * N := by
  have he := lifted_swap hL (hΦ.add (continuous_const (y := 2 * π * N)))
    (fun t => (hs t).trans (Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨N, by simp only [Pi.add_apply]; ring⟩).symm) t₀ h0
  exact congr_fun he

theorem lifted_sum {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {u v w : T → ℝ} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hs : ∀ t, ((u t + v t + w t : ℝ) : Angle) = (π : Angle))
    (t₀ : T) (h0 : u t₀ + v t₀ + w t₀ = -π) :
    ∀ t, u t + v t + w t = -π := by
  have he := lifted_swap ((hu.add hv).add hw) (continuous_const (y := -π))
    (fun t => by rw [Pi.add_apply, Pi.add_apply, hs, Angle.coe_neg, Angle.neg_coe_pi]) t₀ h0
  exact congr_fun he

/-- It suffices that the lifted angle tend to zero; no limit of the principal value is assumed. -/
theorem boundary_zero {T : Type*} {l : Filter T} [l.NeBot] {L Φ : T → ℝ} {N : ℤ}
    (h0 : Tendsto L l (𝓝 0)) (hr : ∀ᶠ t in l, Φ t ∈ Set.Icc 0 π)
    (he : ∀ᶠ t in l, L t = Φ t + 2 * π * N) : N = 0 := by
  have hl := h0.eventually (Ioo_mem_nhds (show -π < (0 : ℝ) by linarith [pi_pos]) pi_pos)
  obtain ⟨t, ⟨a, b⟩, ⟨c, d⟩, e⟩ := (hl.and (hr.and he)).exists
  rcases lt_trichotomy N 0 with hn | hn | hn
  · have hm : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left hm pi_pos.le]
  · exact hn
  · have hm : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    linarith [mul_le_mul_of_nonneg_left hm pi_pos.le]

section
variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] [CompactSpace X]

/-- Compactness puts the pointwise ratio of nearby paths in a single slit plane. -/
theorem arg_ratio_near {H : T × X → ℂ} (hH : Continuous H) (hn : ∀ p, H p ≠ 0) (t : T) :
    ∀ᶠ s in 𝓝 t, Continuous (fun x => (H (s, x) / H (t, x)).arg) := by
  let R (p : T × X) := H p / H (t, p.2)
  have hc : Continuous R :=
    hH.div (hH.comp (continuous_const.prodMk continuous_snd)) (fun _ => hn _)
  have hu : ({t} : Set T) ×ˢ (Set.univ : Set X) ⊆ R ⁻¹' Complex.slitPlane := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    change a = t at ha
    subst a
    change H (t,x) / H (t,x) ∈ Complex.slitPlane
    rw [div_self (hn _)]
    exact Complex.one_mem_slitPlane
  obtain ⟨U, V, hU, _, ht, hva, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (Complex.isOpen_slitPlane.preimage hc) hu
  filter_upwards [hU.mem_nhds (ht rfl)] with s hs
  have hrc : Continuous (fun x => R (s, x)) := hc.comp (continuous_const.prodMk continuous_id)
  exact Complex.continuousOn_arg.comp_continuous hrc
    (fun x => huv ⟨hs, hva (Set.mem_univ _)⟩)

def ArgLift (f : X → ℂ) : Prop :=
  ∃ u : X → ℝ, Continuous u ∧ ∀ x, (u x : Angle) = ((f x).arg : Angle)

/-- A zero-free deformation preserves existence of a continuous real argument. -/
theorem argLift_move [PreconnectedSpace T] {H : T × X → ℂ} (hH : Continuous H)
    (hn : ∀ p, H p ≠ 0) (t : T) (ht : ArgLift (fun x => H (t, x))) (s : T) :
    ArgLift (fun x => H (s, x)) := by
  let S := {a | ArgLift (fun x => H (a, x))}
  have hloc (a : T) : ∀ᶠ b in 𝓝 a, b ∈ S ↔ a ∈ S := by
    filter_upwards [arg_ratio_near hH hn a] with b hb
    constructor
    · rintro ⟨u, hu, he⟩
      refine ⟨_, hu.sub hb, fun x => ?_⟩
      rw [Angle.coe_sub, he, Complex.arg_div_coe_angle (hn _) (hn _), sub_sub_cancel]
    · rintro ⟨u, hu, he⟩
      refine ⟨_, hb.add hu, fun x => ?_⟩
      rw [Pi.add_apply, Angle.coe_add, he, Complex.arg_div_coe_angle (hn _) (hn _), sub_add_cancel]
  have hc : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_, isOpen_iff_mem_nhds.mpr ?_⟩
    · exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (hloc a).mono fun _ hb => fun h => ha (hb.mp h)
    · exact fun a ha => (hloc a).mono fun _ hb => hb.mpr ha
  exact show s ∈ S from (hc.eq_univ ⟨t, ht⟩).symm ▸ Set.mem_univ _

end

theorem path_lift {γ : I → ℂ} (hγ : Continuous γ) (hn : ∀ s, γ s ≠ 0) :
    ArgLift γ := by
  let H (p : I × I) := γ (p.1 * p.2)
  have hH : Continuous H := by
    apply hγ.comp (f := fun p : I × I => p.1 * p.2)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  have h0 : ArgLift (fun x => H (0, x)) :=
    ⟨fun _ => (γ 0).arg, continuous_const, fun x => by simp [H]⟩
  have h := argLift_move hH (fun _ => hn _) 0 h0 1
  simpa [H] using h

/-- The parameter interval may revisit any ray arbitrarily often. -/
noncomputable def variation (γ : I → ℂ) : ℝ := by
  classical
  exact if h : ArgLift γ then h.choose 1 - h.choose 0 else 0

theorem variation_eq_of_lift {γ : I → ℂ} {f : I → ℝ} (hc : Continuous f)
    (hf : ∀ t, (f t : Angle) = ((γ t).arg : Angle)) : variation γ = f 1 - f 0 := by
  have h : ArgLift γ := ⟨f, hc, hf⟩
  unfold variation
  rw [dif_pos h]
  have hd := h.choose_spec
  have he := lifted_swap (hd.1.sub (continuous_const (y := h.choose 0)))
    (hc.sub (continuous_const (y := f 0)))
    (fun t => by rw [Angle.coe_sub, Angle.coe_sub, hd.2, hd.2, hf, hf]) 0 (by simp)
  exact congr_fun he 1

theorem variation_angle {γ : I → ℂ} (hγ : Continuous γ) (hn : ∀ t, γ t ≠ 0) :
    (variation γ : Angle) = ((γ 1).arg : Angle) - ((γ 0).arg : Angle) := by
  obtain ⟨_, hc, hf⟩ := path_lift hγ hn
  rw [variation_eq_of_lift hc hf, Angle.coe_sub, hf, hf]

/-- Continuous variation in a family, including moving endpoints. -/
theorem continuous_variation {T : Type*} [TopologicalSpace T] {H : T × I → ℂ}
    (hH : Continuous H) (hn : ∀ p, H p ≠ 0) :
    Continuous (fun t => variation fun x => H (t, x)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hγ : Continuous (fun x => H (t, x)) := hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨u, hu, he⟩ := path_lift hγ (fun _ => hn _)
  have haux (x : I) : ContinuousAt (fun s => (H (s, x) / H (t, x)).arg + u x) t := by
    have h1 : Continuous (fun s => H (s, x) / H (t, x)) :=
      (hH.comp (continuous_id.prodMk continuous_const)).div_const _
    have h2 : H (t, x) / H (t, x) ∈ Complex.slitPlane := by simp [div_self (hn _)]
    exact ContinuousAt.add (ContinuousAt.comp (f := fun s => H (s,x) / H (t,x))
      (Complex.continuousAt_arg h2) h1.continuousAt) continuousAt_const
  refine ((haux 1).sub (haux 0)).congr ?_
  filter_upwards [arg_ratio_near hH hn t] with s hs
  exact (variation_eq_of_lift (γ := fun x => H (s, x)) (hs.add hu)
    (fun x => by rw [Pi.add_apply, Angle.coe_add, he, Complex.arg_div_coe_angle (hn _) (hn _), sub_add_cancel])).symm

theorem variation_homotopy {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {H : T × I → ℂ} (hH : Continuous H) (hn : ∀ p, H p ≠ 0) (a : T)
    (hs : ∀ t, H (t, 0) = H (a, 0)) (he : ∀ t, H (t, 1) = H (a, 1)) (b : T) :
    variation (fun x => H (b, x)) = variation (fun x => H (a, x)) := by
  have hm (t : T) : (variation (fun x => H (t, x)) : Angle) =
      ((H (t, 1)).arg : Angle) - ((H (t, 0)).arg : Angle) :=
    variation_angle (hH.comp (continuous_const.prodMk continuous_id)) (fun _ => hn _)
  exact congr_fun (lifted_swap (continuous_variation hH hn) (continuous_const
    (y := variation fun x => H (a, x))) (fun t => by rw [hm, hm, hs, he]) a rfl) b

end CFMP7.Winding
