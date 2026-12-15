import Lean_Code.Proofs.Volume.RadialConditional

/-! R2 1903–1923. Assemble the two throughputs and terminal weights,
then apply the annular packing upper bound on the actual disk family. -/
noncomputable section
namespace CFMPA.LengthBudget.Double
open CFMPA.Cover CFMPA.Quant.Axis CFMPA.Quant CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open Finset
open scoped Classical
variable {W : Type} {F : Flow W} {d : ℕ} (r : Double F d)

def endpoint (v : W) : ℝ := if v ∈ Set.range r.terminal then 1/(d:ℝ) else 0
def q (v : W) : ℝ := r.endpoint v + (F.b (r.w true) v + F.b (r.w false) v)

theorem q_nonneg (v : W) : 0 ≤ r.q v := by
  apply add_nonneg _ (add_nonneg ((r.good _).nonneg v) ((r.good _).nonneg v))
  unfold endpoint
  split <;> positivity

def away := {v | Off (r.pole true) (r.pole false) v}
def ring := {v : r.away | v.val ∈ Set.range r.terminal}

theorem endpoint_sum (h : W → ℝ) :
    HasSum (fun v => r.endpoint v * h v) ((1/(d:ℝ)) * ∑ i, h (r.terminal i)) := by
  have H : HasSum (fun v => r.endpoint v * h v)
      (∑ v ∈ univ.image r.terminal, r.endpoint v * h v) :=
    hasSum_sum_of_ne_finset_zero (s:=univ.image r.terminal)
    (f:=fun v => r.endpoint v * h v) (by
      intro v hv
      have hh : v ∉ Set.range r.terminal := by
        rintro ⟨i,rfl⟩
        exact hv (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      simp [endpoint,hh])
  rw [sum_image r.ti.injOn] at H
  simpa only [endpoint,if_pos (Set.mem_range_self _),← mul_sum] using H

variable {n : W → V4} (p : Poles n (r.pole true) (r.pole false)) (hn : WallNormals n)
    {C : ℝ} (hc : 1 ≤ C) (layers : ∀ m z, z ∈ F.G m → Off (r.pole true) (r.pole false) z)
    (links : ∀ m x, -lorentz (n (F.src m x)) (n (F.dst m x)) ≤ C)
    (old : ∀ s i, F.b (r.w s) (r.terminal i) = 0)
    (mass : ∀ s, ∀ t : Finset W, ∑ v ∈ t, (F.b (r.w s) v)^2 ≤ 1.028/d)
    (cap : ∀ s v, F.b (r.w s) v ≤ 0.34/d)
    (apart : Disjoint (Function.support (F.b (r.w true))) (Function.support (F.b (r.w false))))

include hn hc layers links mass in
theorem radial :
    p.H ≤ 2 * ∑' v, r.q v * p.h v := by
  have h := r.together p hn mass hc layers links
  have h1 := r.average p hn mass true
  have h2 := r.average p hn mass false
  rw [h1.tsum_eq,h2.tsum_eq] at h
  have hs := (r.endpoint_sum p.h).add (h1.add h2)
  simp only [q,add_mul]
  rw [hs.tsum_eq]
  exact h

include old in
theorem at_terminal {v : r.away} (hv : v ∈ r.ring) : r.q v.val = 1/(d:ℝ) := by
  obtain ⟨i,hi⟩ := hv
  rw [q,endpoint,← hi,if_pos (Set.mem_range_self _),old,old,add_zero,add_zero]

theorem off_ring {v : r.away} (hv : v ∉ r.ring) :
    r.q v.val = F.b (r.w true) v.val + F.b (r.w false) v.val := by
  rw [q,endpoint,if_neg (show v.val ∉ Set.range r.terminal from hv),zero_add]

include apart in
theorem either (v) : F.b (r.w true) v = 0 ∨ F.b (r.w false) v = 0 :=
  or_iff_not_imp_left.mpr fun h => by
    by_contra he
    exact Set.disjoint_left.mp apart (show v ∈ Function.support _ from h) he

include apart cap in
theorem off_cap {v : r.away} (hv : v ∉ r.ring) : r.q v.val ≤ 0.34/d := by
  rw [r.off_ring hv]
  rcases r.either apart v.val with e|e
  · rw [e,zero_add]; exact cap _ _
  rw [e,add_zero]; exact cap _ _

include old in
theorem ring_square (s : Finset r.away) :
    ∑ v ∈ s.filter (· ∈ r.ring), (r.q v.val)^2 ≤ 1/(d:ℝ) := by
  let t := s.filter (· ∈ r.ring)
  have he : t.image Subtype.val ⊆ univ.image r.terminal := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have hd : t.card ≤ d := by
    have H := card_le_card he
    rwa [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ r.ti,
      card_univ,Fintype.card_fin] at H
  calc
    _ = ∑ _v ∈ t, (1/(d:ℝ))^2 := sum_congr rfl fun v hv => by rw [r.at_terminal old (mem_filter.mp hv).2]
    _ ≤ d * (1/(d:ℝ))^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    _ = _ := by have := r.dpos; field_simp

include mass apart in
theorem radial_square (s : Finset r.away) :
    ∑ v ∈ s.filter (· ∉ r.ring), (r.q v.val)^2 ≤ 2*1.028/(d:ℝ) := by
  let t := s.filter (· ∉ r.ring)
  have h := add_le_add (mass true (t.image Subtype.val)) (mass false (t.image Subtype.val))
  rw [sum_image Subtype.val_injective.injOn,sum_image Subtype.val_injective.injOn,
    ← sum_add_distrib] at h
  rw [show (2:ℝ)*1.028/d = 1.028/d + 1.028/d by ring]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro v hv
  rw [r.off_ring (mem_filter.mp hv).2]
  rcases r.either apart v.val with e|e <;> rw [e] <;> ring

include hn hc layers links old mass cap apart in
theorem upper :
    d*p.H ≤ 1687904/66975 ∧ d*p.H < 25.21 := by
  let Z := fun v : r.away => p.z v.val
  let R := fun v : r.away => p.radius v.val
  refine LengthBudget.upper (d:=(d:ℝ)) (z:=Z) (r:=R) (by exact_mod_cast r.hd)
    p.height.1 (fun i => p.radius_pos hn _) (fun i => p.band hn i.property)
    (fun i j ne => p.apart_disks hn i.property j.property (fun e => ne (Subtype.ext e)))
    (fun v => r.q v.val) r.ring (fun v => r.q_nonneg v.val)
    (fun _ hv => (r.at_terminal old hv).le) (fun _ hv => r.off_cap cap apart hv)
    (r.ring_square old) (r.radial_square mass apart) ?_
  have hsub : Function.support (fun v => r.q v * p.h v) ⊆ r.away := by
    intro v hv
    by_contra h
    change r.q v * p.h v ≠ 0 at hv
    exact hv (by rw [Poles.h,if_neg (show ¬ Off (r.pole true) (r.pole false) v from h),mul_zero])
  have he (v : r.away) : halfWidth Z R v = p.h v.val := by
    rw [Poles.h,if_pos (show Off (r.pole true) (r.pole false) v.val from v.property)]
    rfl
  simp_rw [he]
  rw [tsum_subtype_eq_of_support_subset hsub]
  exact r.radial p hn hc layers links mass

end CFMPA.LengthBudget.Double

