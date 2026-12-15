import Lean_Code.Proofs.Family.Pairing

/-! R2 §11, the two edge cycles. We can avoid cutting the cyclic word.
Adjacent copies force equalities at the ports which identify the five
long-valence paths within every copy, even for the constant B word. -/
namespace CFMPA.Family
open CFMP7
variable {E : Type}

abbrev Read (E : Type) := Fin 3 → Fin 6 → E
def atFace (b : Bool) (x : Read E) (k : Code) (r s : Fin 3) : E :=
  x (tet b k) (Glue.index (vertex b k r) (vertex b k s))

def Internal (b : Bool) (x : Read E) : Prop :=
  ∀ k : Code, k < 8 → ∀ r s, r ≠ s →
    atFace b x k r s = atFace b x (flipCode k) r s

/-- Zero-based ports, in the order of the paper. -/
def ports (b : Bool) (x : Read E) (k l : Code) : Fin 6 → E :=
  ![atFace b x k 0 1,atFace b x k 0 2,atFace b x k 1 2,
    atFace b x l 0 2,atFace b x l 1 2,atFace b x l 0 1]
def L (b : Bool) (x : Read E) := ports b x 8 9
def R (b : Bool) (x : Read E) := ports b x 10 11

/-- True for the last row in the edge table. Slot numbering is 01,02,03,12,13,23. -/
def short : Bool → Read Bool
  | false => ![![false,true,false,false,false,false],
               ![true,true,false,false,false,false],
               ![true,true,false,false,false,false]]
  | true  => ![![true,false,false,false,false,false],
               ![false,true,false,false,true,false],
               ![false,false,true,true,false,false]]

set_option maxHeartbeats 1500000 in
theorem short_preserved : ∀ (b c : Bool) (k : Code), (k < 8 → c = b) →
    ∀ r s, r ≠ s → atFace b (short b) k r s = atFace c (short c) (flipCode k) r s := by
  decide

/-- These local constraints are exactly the common paths R1R2, L3L4,
L6R6 of the two tables, plus the paths involving L1,L2. -/
theorem first_paths (b : Bool) (x : Read E) (h : Internal b x) :
    R b x 0 = R b x 1 ∧ L b x 2 = L b x 3 ∧ L b x 5 = R b x 5 ∧
    (L b x 0 = L b x 1 → R b x 2 = R b x 4) := by
  cases b with
  | false =>
    have h001 : x 0 0 = x 2 4 := h 0 (by decide) 0 1 (by decide)
    have h002 : x 0 2 = x 2 3 := h 0 (by decide) 0 2 (by decide)
    have h012 : x 0 4 = x 2 5 := h 0 (by decide) 1 2 (by decide)
    have h201 : x 0 0 = x 2 2 := h 2 (by decide) 0 1 (by decide)
    have h202 : x 0 1 = x 2 1 := h 2 (by decide) 0 2 (by decide)
    have h212 : x 0 3 = x 2 5 := h 2 (by decide) 1 2 (by decide)
    have h401 : x 1 0 = x 2 0 := h 4 (by decide) 0 1 (by decide)
    have h402 : x 1 2 = x 2 4 := h 4 (by decide) 0 2 (by decide)
    have h412 : x 1 4 = x 2 2 := h 4 (by decide) 1 2 (by decide)
    have h601 : x 1 0 = x 2 1 := h 6 (by decide) 0 1 (by decide)
    have h602 : x 1 1 = x 2 0 := h 6 (by decide) 0 2 (by decide)
    have h612 : x 1 3 = x 2 3 := h 6 (by decide) 1 2 (by decide)
    refine ⟨(h212.trans h012.symm),rfl,(((h602.trans h401.symm).trans h601).trans h202.symm),?_⟩
    intro hLp
    have hL : x 1 4 = x 1 3 := hLp
    exact rfl
  | true =>
    have h001 : x 0 0 = x 1 4 := h 0 (by decide) 0 1 (by decide)
    have h002 : x 0 2 = x 1 3 := h 0 (by decide) 0 2 (by decide)
    have h012 : x 0 4 = x 1 5 := h 0 (by decide) 1 2 (by decide)
    have h201 : x 0 0 = x 2 3 := h 2 (by decide) 0 1 (by decide)
    have h202 : x 0 1 = x 2 4 := h 2 (by decide) 0 2 (by decide)
    have h212 : x 0 3 = x 2 5 := h 2 (by decide) 1 2 (by decide)
    have h401 : x 1 1 = x 2 2 := h 4 (by decide) 0 1 (by decide)
    have h402 : x 1 2 = x 2 1 := h 4 (by decide) 0 2 (by decide)
    have h412 : x 1 5 = x 2 5 := h 4 (by decide) 1 2 (by decide)
    have h601 : x 1 0 = x 1 3 := h 6 (by decide) 0 1 (by decide)
    have h602 : x 1 2 = x 1 0 := h 6 (by decide) 0 2 (by decide)
    have h612 : x 1 4 = x 1 1 := h 6 (by decide) 1 2 (by decide)
    refine ⟨((h212.trans h412.symm).trans h012.symm),(((h002.trans h601.symm).trans h602.symm).trans h402),(((h201.symm.trans h001).trans h612).trans h401),?_⟩
    intro hLp
    have hL : x 0 5 = x 0 1 := hLp
    exact (hL.trans h202)

theorem last_paths (b : Bool) (x : Read E) (h : Internal b x)
    (hLp : L b x 0 = L b x 1) (hRp : R b x 2 = R b x 3)
    (hMp : L b x 2 = L b x 4) :
    L b x 3 = R b x 3 ∧ L b x 0 = L b x 3 ∧
    (R b x 0 = R b x 3 →
    ∀ t j, x t j = L b x (if short b t j then 5 else 3)) := by
  cases b with
  | false =>
    have h001 : x 0 0 = x 2 4 := h 0 (by decide) 0 1 (by decide)
    have h002 : x 0 2 = x 2 3 := h 0 (by decide) 0 2 (by decide)
    have h012 : x 0 4 = x 2 5 := h 0 (by decide) 1 2 (by decide)
    have h201 : x 0 0 = x 2 2 := h 2 (by decide) 0 1 (by decide)
    have h202 : x 0 1 = x 2 1 := h 2 (by decide) 0 2 (by decide)
    have h212 : x 0 3 = x 2 5 := h 2 (by decide) 1 2 (by decide)
    have h401 : x 1 0 = x 2 0 := h 4 (by decide) 0 1 (by decide)
    have h402 : x 1 2 = x 2 4 := h 4 (by decide) 0 2 (by decide)
    have h412 : x 1 4 = x 2 2 := h 4 (by decide) 1 2 (by decide)
    have h601 : x 1 0 = x 2 1 := h 6 (by decide) 0 1 (by decide)
    have h602 : x 1 1 = x 2 0 := h 6 (by decide) 0 2 (by decide)
    have h612 : x 1 3 = x 2 3 := h 6 (by decide) 1 2 (by decide)
    have hL : x 1 4 = x 1 3 := hLp
    have hR : x 0 5 = x 0 2 := hRp
    have hM : x 1 5 = x 1 2 := hMp
    refine ⟨(((((((hM.trans h402).trans h001.symm).trans h201).trans h412.symm).trans hL).trans h612).trans h002.symm),((((h412.trans h201.symm).trans h001).trans h402.symm).trans hM.symm),?_⟩
    intro hNp
    have hN : x 0 3 = x 0 2 := hNp
    intro t j
    fin_cases t <;> fin_cases j
    · exact ((h001.trans h402.symm).trans hM.symm)
    · exact (((h202.trans h601.symm).trans h401).trans h602.symm)
    · exact (((((((h002.trans h612.symm).trans hL.symm).trans h412).trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
    · exact ((((((((hN.trans h002).trans h612.symm).trans hL.symm).trans h412).trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
    · exact ((((((((((h012.trans h212.symm).trans hN).trans h002).trans h612.symm).trans hL.symm).trans h412).trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
    · exact ((((((((hR.trans h002).trans h612.symm).trans hL.symm).trans h412).trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
    · exact (h401.trans h602.symm)
    · exact rfl
    · exact hM.symm
    · exact (((((hL.symm.trans h412).trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
    · exact ((((h412.trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
    · exact rfl
    · exact h602.symm
    · exact ((h601.symm.trans h401).trans h602.symm)
    · exact (((h201.symm.trans h001).trans h402.symm).trans hM.symm)
    · exact ((((((h612.symm.trans hL.symm).trans h412).trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
    · exact (h402.symm.trans hM.symm)
    · exact (((((((((h212.symm.trans hN).trans h002).trans h612.symm).trans hL.symm).trans h412).trans h201.symm).trans h001).trans h402.symm).trans hM.symm)
  | true =>
    have h001 : x 0 0 = x 1 4 := h 0 (by decide) 0 1 (by decide)
    have h002 : x 0 2 = x 1 3 := h 0 (by decide) 0 2 (by decide)
    have h012 : x 0 4 = x 1 5 := h 0 (by decide) 1 2 (by decide)
    have h201 : x 0 0 = x 2 3 := h 2 (by decide) 0 1 (by decide)
    have h202 : x 0 1 = x 2 4 := h 2 (by decide) 0 2 (by decide)
    have h212 : x 0 3 = x 2 5 := h 2 (by decide) 1 2 (by decide)
    have h401 : x 1 1 = x 2 2 := h 4 (by decide) 0 1 (by decide)
    have h402 : x 1 2 = x 2 1 := h 4 (by decide) 0 2 (by decide)
    have h412 : x 1 5 = x 2 5 := h 4 (by decide) 1 2 (by decide)
    have h601 : x 1 0 = x 1 3 := h 6 (by decide) 0 1 (by decide)
    have h602 : x 1 2 = x 1 0 := h 6 (by decide) 0 2 (by decide)
    have h612 : x 1 4 = x 1 1 := h 6 (by decide) 1 2 (by decide)
    have hL : x 0 5 = x 0 1 := hLp
    have hR : x 0 5 = x 2 0 := hRp
    have hM : x 0 2 = x 2 0 := hMp
    refine ⟨((((h402.symm.trans h602).trans h601).trans h002.symm).trans hM),(((((hR.trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402),?_⟩
    intro hNp
    have hN : x 0 3 = x 2 0 := hNp
    intro t j
    fin_cases t <;> fin_cases j
    · exact h201
    · exact ((((((hL.symm.trans hR).trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402)
    · exact (((h002.trans h601.symm).trans h602.symm).trans h402)
    · exact (((((hN.trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402)
    · exact ((((((((h012.trans h412).trans h212.symm).trans hN).trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402)
    · exact (((((hR.trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402)
    · exact (h602.symm.trans h402)
    · exact ((h612.symm.trans h001.symm).trans h201)
    · exact h402
    · exact ((h601.symm.trans h602.symm).trans h402)
    · exact (h001.symm.trans h201)
    · exact (((((((h412.trans h212.symm).trans hN).trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402)
    · exact ((((hM.symm.trans h002).trans h601.symm).trans h602.symm).trans h402)
    · exact rfl
    · exact (((h401.symm.trans h612.symm).trans h001.symm).trans h201)
    · exact rfl
    · exact (((((((h202.symm.trans hL.symm).trans hR).trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402)
    · exact ((((((h212.symm.trans hN).trans hM.symm).trans h002).trans h601.symm).trans h602.symm).trans h402)

variable {n : ℕ} (w : Word n)

theorem const_zmod [NeZero n] (f : ZMod n → E) (h : ∀ i, f i = f (i+1)) (i : ZMod n) :
    f i = f 0 := by
  have H : ∀ k : ℕ, f (k : ZMod n) = f 0 := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ,← h,ih]
  simpa only [ZMod.natCast_zmod_val] using H i.val

theorem path_quotient [NeZero n] (x : ZMod n → Read E) (hi : ∀ i, Internal (w i) (x i))
    (hj : ∀ i p, R (w i) (x i) p = L (w (i+1)) (x (i+1)) p) (i : ZMod n) (t : Fin 3)
    (j : Fin 6) : x i t j = L (w 0) (x 0) (if short (w i) t j then 5 else 3) := by
  have fs := fun i => first_paths (w i) (x i) (hi i)
  have prev : ∀ i p, L (w i) (x i) p = R (w (i-1)) (x (i-1)) p := by
    intro i p
    rw [hj,sub_add_cancel]
  have lp : ∀ i, L (w i) (x i) 0 = L (w i) (x i) 1 := by
    intro i
    rw [prev i 0, prev i 1]
    exact (fs _).1
  have rp : ∀ i, R (w i) (x i) 2 = R (w i) (x i) 3 := by
    intro i
    rw [hj i 2,hj i 3]
    exact (fs _).2.1
  have mp : ∀ i, L (w i) (x i) 2 = L (w i) (x i) 4 := by
    intro i
    rw [prev i 2,prev i 4]
    exact (fs _).2.2.2 (lp _)
  have ls := fun i => last_paths (w i) (x i) (hi i) (lp i) (rp i) (mp i)
  have np : R (w i) (x i) 0 = R (w i) (x i) 3 := by
    rw [hj i 0,hj i 3]
    exact (ls _).2.1
  rw [(ls i).2.2 np t j]
  split
  · exact const_zmod (fun a => L (w a) (x a) 5)
      (fun a => (fs a).2.2.1.trans (hj a 5)) i
  · exact const_zmod (fun a => L (w a) (x a) 3)
      (fun a => (ls a).1.trans (hj a 3)) i

end CFMPA.Family
