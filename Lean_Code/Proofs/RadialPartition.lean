import Lean_Code.Proofs.Cover.RadialSupport
import Lean_Code.Proofs.Volume.Swap
import Lean_Code.Proofs.Volume.Grouping

/-! R2 L823,1260–1276. Restrict the virtual positions to the actual
support. A single partition works for every colour simultaneously. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q}
variable (a : w.Address V)

abbrev Later := Σ n : ℕ, Position (n+1)
def whereAt (p : Later) (s : Bool) : Position (p.1+1) :=
  if s then swapPos _ p.2 else p.2
def region (p : Later) (s : Bool) : Set (Support a) :=
  {v | v.val ∈ a.pieces (p.1+1) (whereAt p s) ∧ a.flow.b (side s) v.val ≠ 0}

theorem exclusive {s : Bool} {v : V} (h : a.flow.b (side s) v ≠ 0) :
    a.flow.b (side (!s)) v = 0 := by
  by_contra ne
  have H := a.unique h ne
  cases s <;> simp at H

theorem cover_later (v : Support a) (hv : v.val ∉ a.G 0) :
    ∃ p, v ∈ region a p true ∨ v ∈ region a p false := by
  obtain ⟨s,hs⟩ := v.property
  obtain ⟨n,hv',_⟩ := a.served hs
  obtain ⟨c,hc,_⟩ := a.complete (a.good _) (Nat.zero_le _) hv' hs
  obtain _|n := n
  · exact (hv hv').elim
  cases s
  · exact ⟨⟨n,c⟩,.inr ⟨hc,hs⟩⟩
  refine ⟨⟨n,(swapPos _).symm c⟩,.inl ⟨?_,hs⟩⟩
  simpa [whereAt] using hc

def gross (p : Later) := group (p.1+1) (side false (p.1+2)) p.2
def dyed (p : Later) (i : Fin 4) (k : Bool) :=
  group (p.1+1) (dye false i k (p.1+2)) p.2
def shareAt (p : Later) : Annulus.Flow.Color (Fin 4) → ℝ
  | none => gross p - ∑ i, ∑ k, dyed p i k
  | some (i,k) => dyed p i k

theorem gross_swap (p : Later) (s : Bool) :
    group (p.1+1) (side s (p.1+2)) (whereAt p s) = gross p := by
  cases s
  · rfl
  exact (group_weight_swap _ _).symm

theorem dyed_swap (p : Later) (s : Bool) (i k) :
    group (p.1+1) (dye s i k (p.1+2)) (whereAt p s) = dyed p i k := by
  cases s
  · rfl
  exact (group_dye_swap false i k _ _).symm

theorem shareAt_sum (p : Later) : ∑ c, shareAt p c = gross p := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  exact sub_add_cancel _ _

theorem shareAt_color (p : Later) :
    (∑ c, shareAt p c * Annulus.Flow.colored c) = ∑ i, ∑ k, dyed p i k := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp [Annulus.Flow.colored,shareAt]

theorem restrict_sum (p : Later) (s : Bool) (f : V → ℝ) (g : Support a → ℝ)
    (zero : ∀ v, v ∈ a.pieces (p.1+1) (whereAt p s) → a.flow.b (side s) v = 0 → f v = 0)
    (on : ∀ v ∈ region a p s, g v = f v.val) :
    HasSum ((region a p s).indicator g) (∑ v ∈ a.pieces (p.1+1) (whereAt p s), f v) := by
  let D := a.pieces (p.1+1) (whereAt p s)
  let k := (D : Set V).indicator f
  have h : HasSum k (∑ v ∈ D, f v) := by
    have H : HasSum k (∑ v ∈ D, k v) := hasSum_sum_of_ne_finset_zero (s := D) (f := k)
      (fun v hv => Set.indicator_of_notMem hv f)
    rwa [sum_congr rfl (show ∀ v ∈ D, k v = f v from fun v hv => Set.indicator_of_mem hv f)] at H
  have he : (region a p s).indicator g = k ∘ Subtype.val := by
    funext v
    by_cases hr : v ∈ region a p s
    · exact (Set.indicator_of_mem hr g).trans ((on v hr).trans (Set.indicator_of_mem hr.1 f).symm)
    rw [Set.indicator_of_notMem hr,Function.comp_apply]
    by_cases hd : v.val ∈ D
    · exact ((Set.indicator_of_mem hd f).trans (zero v.val hd (by_contra fun hh => hr ⟨hd,hh⟩))).symm
    exact (Set.indicator_of_notMem hd f).symm
  rw [he]
  refine (hasSum_subtype_iff_of_support_subset ?_).mpr h
  intro v hv
  refine ⟨s,fun eh => hv ?_⟩
  by_cases hd : v ∈ D
  · exact (Set.indicator_of_mem hd f).trans (zero v hd eh)
  exact Set.indicator_of_notMem hd f

end CFMPA.Radial
