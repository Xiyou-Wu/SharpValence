import Lean_Code.Foundations.Winding.Sectors
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! R2 Lemma 7.2. The signed-area computation in incidence coordinates.
A corner is a face and a local vertex. Distinct corners are always counted
separately, even in a face with repeated global vertices. -/
noncomputable section
namespace CFMPA.Sharp
open Real MeasureTheory
open scoped Classical

abbrev Dart (F : Type) := F × Fin 3
variable {F V : Type} [Fintype F] [Fintype V]

def atVertex (v : Dart F → V) (θ : Dart F → ℝ) (x : V) :=
  ∑ j ∈ Finset.univ.filter (fun j => v j = x), θ j

omit [Fintype V] in
theorem winding_integer (v : Dart F → V) (next : Equiv.Perm (Dart F))
    (hv : ∀ j, v (next j) = v j) (u : Dart F → Angle) (θ : Dart F → ℝ)
    (ht : ∀ j, (θ j : Angle) = u (next j) - u j) (x : V) :
    ∃ k : ℤ, atVertex v θ x = 2*π*k := by
  let S := Finset.univ.filter (fun j => v j = x)
  have he : ∑ j ∈ S, u (next j) = ∑ j ∈ S, u j := by
    refine Finset.sum_bij' (fun j _ => next j) (fun j _ => next.symm j)
      ?_ ?_ (fun _ _ => next.symm_apply_apply _) (fun _ _ => next.apply_symm_apply _)
      (fun _ _ => rfl)
    · simp [S,hv]
    · intro j hj
      simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,
        ← hv (next.symm j),next.apply_symm_apply] using hj
  have H : ((atVertex v θ x) : Angle) = ((0 : ℝ) : Angle) := by
    change Angle.coeHom (∑ j ∈ S, θ j) = _
    rw [map_sum]
    simp only [Angle.coe_coeHom,ht,Finset.sum_sub_distrib,he,sub_self,Angle.coe_zero]
  simpa only [sub_zero] using Angle.angle_eq_iff_two_pi_dvd_sub.mp H

theorem sum_corners (v : Dart F → V) (θ : Dart F → ℝ) :
    ∑ f, ∑ i, θ (f,i) = ∑ x, atVertex v θ x := by
  rw [← Fintype.sum_prod_type θ]
  exact (Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := v)
    (fun _ _ => Finset.mem_univ _) θ).symm

def reversals (η : F → ℝ) := (Finset.univ.filter (fun f => η f = -1)).card

private theorem signs_sum (η : F → ℝ) (hs : ∀ f, η f = 1 ∨ η f = -1) :
    ∑ f, η f = (Fintype.card F : ℝ) - 2*reversals η := by
  have h (f) : η f = 1 - (if η f = -1 then (2 : ℝ) else 0) := by
    rcases hs f with e|e <;> norm_num [e]
  rw [Finset.sum_congr rfl (fun f _ => h f),Finset.sum_sub_distrib,← Finset.sum_filter]
  simp [reversals,mul_comm]

/-- First count, including signs and multiplicity. -/
theorem sum_signed_area (v : Dart F → V) (θ : Dart F → ℝ) (k : V → ℤ)
    (hk : ∀ x, atVertex v θ x = 2*π*k x) (η A : F → ℝ)
    (hs : ∀ f, η f = 1 ∨ η f = -1)
    (ha : ∀ f, η f * A f = π * η f - ∑ i, θ (f,i)) :
    ∑ f, η f * A f = π * (Fintype.card F - (2 : ℝ)*reversals η) -
      2*π*∑ x, (k x : ℝ) := by
  rw [Finset.sum_congr rfl (fun f _ => ha f),Finset.sum_sub_distrib,
    ← Finset.mul_sum,signs_sum η hs,sum_corners v θ]
  simp only [hk,Finset.mul_sum]

/-- Second count by integration of the signed regular-fiber formula.
The curvature and local multiplicity identities are kept explicit. -/
theorem degree_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (d χY : ℤ) (η A : F → ℝ) (n : F → Y → ℕ)
    (hdeg : ∀ᵐ y ∂μ, ∑ f, η f * (n f y : ℝ) = d)
    (hi : ∀ f, Integrable (fun y => (n f y : ℝ)) μ)
    (ha : ∀ f, ∫ y, (n f y : ℝ) ∂μ = A f)
    (hY : μ.real Set.univ = -2 * π * χY) :
    ∑ f, η f * A f = -2 * π * d * χY := by
  have H := integral_congr_ae hdeg
  rw [integral_finset_sum _ (fun f _ => (hi f).const_mul (η f)),integral_const,hY] at H
  simp only [integral_const_mul,ha,smul_eq_mul] at H
  exact H.trans (by ring)

theorem turn_area (v : Dart F → V) (θ : Dart F → ℝ) (k : V → ℤ)
    (hk : ∀ x, atVertex v θ x = 2*π*k x) (η A : F → ℝ)
    (hs : ∀ f, η f = 1 ∨ η f = -1)
    (ha : ∀ f, η f * A f = π * η f - ∑ i, θ (f,i))
    (d χX χY : ℤ) (hc : 2*χX = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hy : ∑ f, η f * A f = -2 * π * d * χY) :
    (reversals η : ℤ) + ∑ x, (k x - 1) = d*χY - χX := by
  have he := (sum_signed_area v θ k hk η A hs ha).symm.trans hy
  have hχ : (2:ℝ)*χX = 2*(Fintype.card V : ℝ) - Fintype.card F := by exact_mod_cast hc
  suffices H : (reversals η : ℝ) + ∑ x, ((k x : ℝ) - 1) = d*(χY:ℝ) - χX by
    exact_mod_cast H
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  apply mul_left_cancel₀ pi_pos.ne'
  linear_combination -he/2 + π*hχ/2

theorem no_reversals (η : F → ℝ) (hs : ∀ f, η f = 1 ∨ η f = -1)
    (k : V → ℤ) (hp : ∀ x, 0 < k x)
    (h : (reversals η : ℤ) + ∑ x, (k x - 1) = 0) :
    (∀ f, η f = 1) ∧ (∀ x, k x = 1) := by
  have hn (x : V) (_ : x ∈ Finset.univ) : 0 ≤ k x - 1 := by have := hp x; omega
  have h0 := Finset.sum_nonneg hn
  have h1 : reversals η = 0 := by omega
  have h2 : ∑ x, (k x - 1) = 0 := by omega
  constructor
  · intro f
    rcases hs f with e|e
    · exact e
    unfold reversals at h1
    have hh : f ∈ Finset.univ.filter (fun a => η a = -1) := Finset.mem_filter.mpr ⟨Finset.mem_univ f,e⟩
    rw [Finset.card_eq_zero.mp h1] at hh
    exact (Finset.notMem_empty _ hh).elim
  · intro x
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp h2 x (Finset.mem_univ _))

/-- Openness plus one sheet on a dense set gives a global homeomorphism.
No local statement at a point on the edge graph is assumed beyond openness. -/
theorem homeo_of_dense_sheet {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] (f : X → Y) (hc : Continuous f)
    (ho : IsOpenMap f) (h : Dense {y | ∃! x, f x = y}) : ∃ e : X ≃ₜ Y, ⇑e = f := by
  have hs : Function.Surjective f := by
    intro y
    have H := h y
    exact closure_minimal (s := {y | ∃! x, f x = y})
      (fun z hz => hz.exists) (isCompact_range hc).isClosed H
  have hi : Function.Injective f := by
    intro x z he
    by_contra hn
    obtain ⟨U,V,hu,hv,hx,hz,hd⟩ := t2_separation hn
    obtain ⟨y,hy,⟨u,hu',huy⟩,⟨v,hv',hvy⟩⟩ :=
      h.exists_mem_open ((ho U hu).inter (ho V hv))
        ⟨f x,⟨x,hx,rfl⟩,⟨z,hz,he.symm⟩⟩
    exact Set.disjoint_left.mp hd hu' ((hy.unique huy hvy).symm ▸ hv')
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hc ho,rfl⟩

end CFMPA.Sharp
