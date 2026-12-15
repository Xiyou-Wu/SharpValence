import Lean_Code.Foundations.Flow.BilledLayers

/-! No matching or estimate is assumed. The only possible multiple source
    is a face tip. A compatible pair can appear in either enumeration order. -/
namespace CFMP7.Flow
open Finset Ball Side Row
noncomputable section

def Fits (x y : Inlet) : Prop :=
  ∃ i : Side, D (ratio i) ≤ factor x ∧ D (ratio i)⁻¹ ≤ factor y

def Compatible (x y : Inlet) : Prop := Fits x y ∨ Fits y x

/-- All legal positive prices finance one of the singleton fans.
    This choice supplies at least the bare, terminal step. -/
theorem one_fan (x : Inlet) (h : value x ≠ 0) :
    ∃ send, Fan [x] send (value x) := by
  have hn : factor x ≠ 0 := by
    intro he
    change cost x.1.1 x.2 = 0 at he
    simp [value,fraction,he] at h
  have hp : 2.944 ≤ factor x := by
    obtain ⟨⟨t,w⟩,k⟩ := x
    fin_cases k <;> cases t with
    | two a b => cases a <;> cases b <;> norm_num [factor,cost,D,ratio] at hn ⊢
    | _ => norm_num [factor,cost,D,ratio] at hn <;> norm_num [factor,cost,D,ratio]
  exact ⟨_,.priv x .j2solo hp⟩

theorem two_fan {x y : Inlet} (h : Fits x y) :
    ∃ send, Fan [x,y] send (([x,y].map value).sum) := by
  obtain ⟨i,hx,hy⟩ := h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact ⟨_,.pair x y i hx hy⟩

namespace Schedule
variable {V : Type} [DecidableEq V] {B : Batch V} (s : Schedule B)

def hits (i : V) (p : s.Port) := s.lands p = i ∧ value (s.inlet p) ≠ 0

def Binary : Prop :=
  ∀ i p q, s.hits i p → s.hits i q → p ≠ q →
    Compatible (s.inlet p) (s.inlet q) ∧ ∀ z, s.hits i z → z = p ∨ z = q

variable {s}

omit [DecidableEq V] in
theorem Binary.localPorts (h : s.Binary) (i : V) :
    ∃ (l : List s.Port) (send : List Edge), l.Nodup ∧ (∀ p, p ∈ l ↔ s.hits i p) ∧
      (l.map s.inlet ≠ [] → Fan (l.map s.inlet) send (((l.map s.inlet).map value).sum)) := by
  by_cases hh : ∃ p, s.hits i p
  · obtain ⟨p,hp⟩ := hh
    by_cases hq : ∃ q, s.hits i q ∧ p ≠ q
    · obtain ⟨q,hq,hne⟩ := hq
      obtain ⟨hf,hu⟩ := h i p q hp hq hne
      rcases hf with hf|hf
      · obtain ⟨send,hs⟩ := two_fan hf
        refine ⟨[p,q],send,by simp [hne],?_,fun _ => hs⟩
        intro z
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact ⟨by rintro (rfl|rfl) <;> assumption, hu z⟩
      · obtain ⟨send,hs⟩ := two_fan hf
        refine ⟨[q,p],send,by simp [hne.symm],?_,fun _ => hs⟩
        intro z
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact ⟨by rintro (rfl|rfl) <;> assumption, fun hz => (hu z hz).symm⟩
    · obtain ⟨send,hs⟩ := one_fan _ hp.2
      refine ⟨[p],send,by simp,?_,?_⟩
      · intro z
        rw [List.mem_singleton]
        exact ⟨by rintro rfl; assumption,fun hz => by
          by_contra hn
          exact hq ⟨z,hz,Ne.symm hn⟩⟩
      · simpa using hs
  · exact ⟨[],[],List.nodup_nil,fun p => by simp [show ¬ s.hits i p from fun hp => hh ⟨p,hp⟩],
      by simp⟩

theorem Binary.charges (h : s.Binary) {es : List Edge} (hs : s.bills.Subperm es) :
    Nonempty (s.Charges es) := by
  choose l send hl he hf using h.localPorts
  exact ⟨⟨⟨l,hl,he⟩,hs,send,hf⟩⟩

omit [DecidableEq V] in
/-- Alternative first-round criterion: only terminal slots 2 and 3 of
    ordinary spokes may coalesce. A third simultaneous source is absent. -/
theorem binary_nn (row : ∀ e, s.row e = two N N)
    (collision : ∀ p q : s.Port, p ≠ q → s.lands p = s.lands q →
      (p.2 = 2 ∨ p.2 = 3) ∧ ∀ z, s.lands z = s.lands p → z = p ∨ z = q) :
    s.Binary := by
  intro i p q hp hq hn
  have he := hp.1.trans hq.1.symm
  obtain ⟨h1,h2⟩ := collision p q hn he
  refine ⟨.inl ⟨N,?_,?_⟩, fun z hz => h2 z (hz.1.trans hp.1.symm)⟩
  · rcases h1 with h|h <;> simp [factor,inlet,bill,row,cost,h]
  · rcases (collision q p hn.symm he.symm).1 with h|h <;>
      simp [factor,inlet,bill,row,cost,h,ratio]

end Schedule
end
end CFMP7.Flow
