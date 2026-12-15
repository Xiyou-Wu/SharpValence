import Lean_Code.Proofs.Quant.SplittingStrong

/-! R2 §8. The same ticket algorithm, now with two cyclic lists of
all d spokes as initial data. No blocked endpoint or angular root. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset
abbrev Size := {n : ℕ // 7 ≤ n}
variable (D : Size)
abbrev Root := Bool × Fin D.val

def next (i : Fin D.val) (u : Bool) : Fin D.val :=
  ⟨if u then nxt D.val i.val else Belt.prev D.val i.val,by
    have := D.property
    unfold nxt Belt.prev; split_ifs <;> omega⟩

theorem flip (i : Fin D.val) (u : Bool) : next D (next D i u) (!u) = i := by
  apply Fin.ext
  have := D.property
  cases u <;> simp only [next,nxt,Belt.prev,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> first | contradiction | omega

def root : Program (Root D) where
  last _ := 3
  flow i := some i.1.toNat
  dir _ := false
  mark _ _ _ := False
  same i j := i = j
  refl _ := rfl
  near i j u := j = (i.1,next D i.2 u)

def schedule : ℕ → Σ X : Type, Program X :=
  Nat.rec ⟨Root D,root D⟩ (fun _ q => ⟨q.2.Ticket,q.2.next⟩)

abbrev X (n : ℕ) := (schedule D n).1
abbrev p (n : ℕ) : Program (X D n) := (schedule D n).2

instance finiteX : ∀ n : ℕ, Fintype (X D n) :=
  Nat.rec (inferInstance : Fintype (Root D)) (fun n ih => @ticketFinite _ ih (p D n))

def style : ∀ n, X D n → Style :=
  Nat.rec (fun _ : Root D => Style.middle false)
    (fun n old (x : (p D n).Ticket) => (old x.parent).spawn x.role x.slot)

theorem stable (n : ℕ) : (p D n).Stable := by
  induction n with
  | succ n ih => exact ih.advance
  | zero =>
    change (root D).Stable
    refine ⟨fun _ => by exact Nat.le_succ _,fun h e => Eq.trans h e,fun h => Eq.symm h,?_,?_,?_,?_⟩
    · rintro i j (e : i = j)
      subst j; exact ⟨rfl,rfl,rfl⟩
    · rintro i j u (h : j = _)
      subst j; simp [root,flip]
    · rintro i j k u (e : i = j) h
      subst j; exact h
    · exact fun h g => Eq.trans h (Eq.symm g)

end CFMPA.Quant.Physical.Cycle
