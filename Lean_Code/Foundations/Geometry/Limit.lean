import Lean_Code.Foundations.Geometry.Length

/-! R1 §6. Joint diagonal limits, indexed by lifted edges.
    A slot and a step of a marked edge walk each read six lifted lengths.
    The ordering at a step starts with the visited edge. -/
noncomputable section
namespace CFMP7.Limits
open Filter Real
open scoped Topology

variable {E T : Type}

/-- "Eventually" is coordinatewise. Do not require a ball containing all lifts. -/
theorem diagonal [Countable E] (L : ℕ → E → ℝ)
    (lo hi : E → ℝ) (hne : ∀ e, lo e ≤ hi e)
    (hb : ∀ e, ∀ᶠ n in atTop, lo e ≤ L n e ∧ L n e ≤ hi e) :
    ∃ l ∈ Set.Icc lo hi, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (L ∘ φ) atTop (𝓝 l) := by
  let L' (n : ℕ) (e : E) :=
    if lo e ≤ L n e ∧ L n e ≤ hi e then L n e else lo e
  have h : ∀ n, L' n ∈ Set.Icc lo hi := by
    intro n
    constructor <;> intro e <;> unfold L' <;> split
    · exact ‹_ ∧ _›.1
    · exact le_rfl
    · exact ‹_ ∧ _›.2
    · exact hne e
  obtain ⟨l,hl,φ,hφ,hL⟩ := isCompact_Icc.tendsto_subseq h
  refine ⟨l,hl,φ,hφ,tendsto_pi_nhds.mpr fun e => ?_⟩
  apply (tendsto_pi_nhds.mp hL e).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (hb e)] with n hn
  exact if_pos hn

def X (L : E → ℝ) (e : E) := cosh (L e)

def Δ (L : E → ℝ) (s : Fin 6 → E) :=
  Gram.delta (X L (s 0)) (X L (s 1)) (X L (s 2)) (X L (s 3)) (X L (s 4)) (X L (s 5))

def θ (L : E → ℝ) (s : Fin 6 → E) :=
  Gram.angle (X L (s 0)) (X L (s 1)) (X L (s 2)) (X L (s 3)) (X L (s 4)) (X L (s 5))

theorem continuous_Δ (s : Fin 6 → E) : Continuous (fun L => Δ L s) := by
  unfold Δ X Gram.delta
  fun_prop

theorem continuous_θ (s : Fin 6 → E) : Continuous (fun L => θ L s) := by
  unfold θ X
  apply Gram.continuous_angle <;> first | fun_prop | exact fun _ => Gram.cosh_ge_one _

theorem ordinary_limit [Countable E] (L : ℕ → E → ℝ) (slot : T → Fin 6 → E)
    (degree : E → ℕ) (walk : (e : E) → Fin (degree e) → Fin 6 → E)
    (floor : E → ℝ) (hp : ∀ e, 0 < floor e)
    (hl : ∀ e, ∀ᶠ n in atTop, floor e ≤ L n e ∧ L n e < 4)
    (hd : ∀ t, ∀ᶠ n in atTop, 1/3000 < Δ (L n) (slot t))
    (ha : ∀ e, ∀ᶠ n in atTop, ∑ i, θ (L n) (walk e i) = 2*π) :
    ∃ l : E → ℝ, (∀ e, 0 < l e ∧ l e ≤ 4) ∧ (∀ e, 1 < X l e) ∧
      (∀ t, 1/3000 ≤ Δ l (slot t)) ∧ (∀ e, ∑ i, θ l (walk e i) = 2*π) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (L ∘ φ) atTop (𝓝 l) := by
  have hne (e : E) : floor e ≤ 4 := by
    obtain ⟨n,hf,hu⟩ := (hl e).exists
    exact hf.trans hu.le
  obtain ⟨l,h,φ,hφ,hL⟩ := diagonal L floor (fun _ => 4) hne
    (fun e => (hl e).mono fun _ hn => ⟨hn.1,hn.2.le⟩)
  have hpos (e : E) : 0 < l e := (hp e).trans_le (h.1 e)
  refine ⟨l, fun e => ⟨hpos e, h.2 e⟩, fun e => Gram.cosh_gt_one (hpos e), ?_, ?_,
    φ, hφ, hL⟩
  · intro t
    apply ge_of_tendsto ((continuous_Δ (slot t)).continuousAt.tendsto.comp hL)
    filter_upwards [hφ.tendsto_atTop.eventually (hd t)] with n hn
    exact hn.le
  · intro e
    have hc : Continuous (fun u => ∑ i, θ u (walk e i)) :=
      continuous_finset_sum _ (fun i _ => continuous_θ (walk e i))
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hL)
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually (ha e)] with n hn
    exact hn.symm

end CFMP7.Limits
