import Lean_Code.Interfaces.Ends
import Lean_Code.Proofs.Cover.Converse

/-! R2 lines 212 and 301–305. A frame starts with the two ordered endpoints
of an edge and crosses the face opposite its third label. It then crosses
the other incident face, and so on. The circuit stops at the *first* return
to the original tetrahedron and unordered slot. This input does not require
an orientation, a global direction on each edge or a condition on every path. -/
noncomputable section
namespace CFMPA.Review.Circuit
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Cover CFMPA.Cover.Ring
open scoped Classical
variable {T : Type} (P : Pairing T)

def atSlot (w : Frame T) : SlotAt T := (w.1, Glue.index (w.2 0) (w.2 1))

def First (w : Frame T) (n : ℕ) : Prop :=
  0 < n ∧ atSlot ((step P)^[n] w) = atSlot w ∧
  ∀ m : ℕ, 0 < m → m < n → atSlot ((step P)^[m] w) ≠ atSlot w

def FixesEnds : Prop :=
  ∀ (w : Frame T) (n : ℕ), First P w n →
    ((step P)^[n] w).2 0 = w.2 0 ∧ ((step P)^[n] w).2 1 = w.2 1

theorem first_fixes_frame (h : FixesEnds P) (w : Frame T) (n : ℕ)
    (hn : First P w n) : (step P)^[n] w = w := by
  obtain ⟨h0,h1⟩ := h w n hn
  have ht := congrArg Prod.fst hn.2.1
  rcases two_orders h0 h1 with eq | eq
  · exact Prod.ext ht eq
  · exact (no_reverse P n w (Prod.ext ht eq)).elim

theorem all_returns (h : FixesEnds P) (w : Frame T) (n : ℕ)
    (hn : atSlot ((step P)^[n] w) = atSlot w) : (step P)^[n] w = w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      rfl
    by_cases part : ∃ m : ℕ, 0 < m ∧ m < n ∧ atSlot ((step P)^[m] w) = atSlot w
    · obtain ⟨m,hm,lt,ret⟩ := part
      have shorter : (step P)^[n] w = (step P)^[n-m] w := by
        conv => lhs; rw [← Nat.sub_add_cancel lt.le, Function.iterate_add_apply, ih m lt ret]
      rw [shorter] at hn ⊢
      exact ih (n-m) (by omega) hn
    · exact first_fixes_frame P h w n
        ⟨Nat.pos_of_ne_zero hz,hn,fun m hm lt ret => part ⟨m,hm,lt,ret⟩⟩

variable [Fintype T]

theorem exists_first (w : Frame T) : ∃ n, First P w n := by
  have H : ∃ n : ℕ, 0 < n ∧ atSlot ((step P)^[n] w) = atSlot w :=
    ⟨Function.minimalPeriod (step P) w,
     Function.minimalPeriod_pos_of_mem_periodicPts ((step_injective P).mem_periodicPts w),
     congrArg atSlot (Function.isPeriodicPt_minimalPeriod (step P) w)⟩
  exact ⟨Nat.find H,(Nat.find_spec H).1,(Nat.find_spec H).2,
         fun _ hp lt ret => Nat.find_min H lt ⟨hp,ret⟩⟩

theorem fixesEnds_iff : FixesEnds P ↔ NoReturn P := by
  constructor
  · intro h t j k jk path
    let record : Quot (Cross P) → Set (Set (Frame T)) :=
      Quot.lift (fun s => Ring.pole P s.1 s.2.1 s.2.2) (by
        rintro _ _ ⟨u,i,a,b,ai,bi,_⟩
        exact pole_across P u i a b ai bi)
    have hrec : Ring.pole P t j k = Ring.pole P t k j :=
      congrArg record (Quot.eq.mpr path)
    obtain ⟨a,a0,a1⟩ := ordered_frame j k jk
    have H : orbit P (t,a) ∈ Ring.pole P t j k := ⟨a,a0,a1,rfl⟩
    rw [hrec] at H
    obtain ⟨b,b0,b1,eq⟩ := H
    have hmem := mem_orbit P (t,b)
    rw [eq] at hmem
    obtain ⟨n,hn⟩ := hmem
    have closed : atSlot ((step P)^[n] (t,a)) = atSlot (t,a) := by
      rw [hn]
      simp only [atSlot,a0,a1,b0,b1,Glue.index_symm k j]
    have same := hn.symm.trans (all_returns P h _ _ closed)
    have e : b 0 = a 0 := congrArg (fun w : Frame T => w.2 0) same
    exact jk (a0.symm.trans (e.symm.trans b0))
  · intro h w n hn
    have hf := noFlip_of_coherent P ((noReturn_iff_coherent P).mp h)
    have eq : (step P)^[n] w = w := returned P hf ⟨n,rfl⟩ hn.2.1
    rw [eq]
    exact ⟨rfl,rfl⟩

end CFMPA.Review.Circuit

#print axioms CFMPA.Review.Circuit.exists_first
#print axioms CFMPA.Review.Circuit.fixesEnds_iff
