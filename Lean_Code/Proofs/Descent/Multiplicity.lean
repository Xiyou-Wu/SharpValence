import Lean_Code.Proofs.Descent.Classification

/-! Counting representatives of a fixed topological class. Translating
all triangle potentials by one element and all vertex potentials by its
negative is the only ambiguity on a connected link. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ
open scoped Classical

variable {T : Type} (P : Pairing T)

abbrev EndsColor := {c : Occ T → F // AtVertex P c}
abbrev Parameter := (Triangle T → F) × EndsColor P

def shift (c : Color P) (a : Parameter P) : Color P := by
  refine ⟨fun s => c.val s + a.1 s.1 + a.2.val s,?_⟩
  intro t i l li j k ji ki jl kl
  have H := c.property t i l li j k ji ki jl kl
  dsimp only
  rw [a.2.property t i l li j ji jl,a.2.property t i l li k ki kl]
  simp only [mark,across] at H ⊢
  linear_combination H

variable [Finite T]
abbrev Fiber (z : Germ.Class (Rim P)) := {c : Color P // code P c = z}

theorem shift_code (c : Color P) (a : Parameter P) : code P (shift P c a) = code P c := by
  apply (code_eq P _ _).mpr
  refine ⟨a.1,?_⟩
  intro t i l li j ji jl
  dsimp only [shift]
  rw [a.2.property t i l li j ji jl]
  abel

def package {z : Germ.Class (Rim P)} (c : Fiber P z) (o : Triangle T)
    (a : Parameter P) : Fiber P z × F :=
  (⟨shift P c.val a,(shift_code P c.val a).trans c.property⟩,a.1 o)

theorem package_inj (conn : Conn P) {z : Germ.Class (Rim P)} (c : Fiber P z) (o : Triangle T) :
    Function.Injective (package P c o) := by
  intro a b h
  have h0 : a.1 o = b.1 o := congrArg Prod.snd h
  have eq (s : Occ T) : a.1 s.1 + a.2.val s = b.1 s.1 + b.2.val s := by
    have H := congrFun (congrArg (fun q : Fiber P z × F => q.1.val.val) h) s
    dsimp only [package,shift] at H
    linear_combination H
  have step (t : T) (i l : Idx) (li : l ≠ i) :
      a.1 (t,i) - b.1 (t,i) = a.1 (P.mate t l,P.label t l i) - b.1 (P.mate t l,P.label t l i) := by
    obtain ⟨j,ji,jl⟩ := third i l
    have E := eq (mark t i j ji)
    rw [a.2.property t i l li j ji jl,b.2.property t i l li j ji jl] at E
    have H := eq (across P t i l j ji)
    dsimp only [mark,across] at E H
    linear_combination E - H
  have he (t : Triangle T) : a.1 t = b.1 t :=
    sub_eq_zero.mp ((conn (fun s => a.1 s - b.1 s) step t o).trans (sub_eq_zero.mpr h0))
  refine Prod.ext (funext he) (Subtype.ext ?_)
  funext s
  exact add_left_cancel ((congrArg (· + a.2.val s) (he s.1).symm).trans (eq s))

theorem package_onto {z : Germ.Class (Rim P)} (c : Fiber P z) (o : Triangle T) :
    Function.Surjective (package P c o) := by
  rintro ⟨d,r⟩
  obtain ⟨a,ha⟩ := (code_eq P d.val c.val).mp (d.property.trans c.property.symm)
  let t (j) := a j + (r-a o)
  let v (s : Occ T) := (d.val.val s - c.val.val s - a s.1) - (r-a o)
  have hv : AtVertex P v := by
    intro w i l li j ji jl
    exact congrArg (· - (r-a o)) (ha w i l li j ji jl)
  refine ⟨(t,⟨v,hv⟩),Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_⟩
  · funext s
    dsimp only [package,shift,t,v]
    abel
  · dsimp only [package,t]
    abel

theorem fiber_card [Nonempty T] (conn : Conn P) (z : Germ.Class (Rim P)) :
    Nat.card (Fiber P z) * Nat.card F = Nat.card (Parameter P) := by
  obtain ⟨c,hc⟩ := code_surjective P z
  let d : Fiber P z := ⟨c,hc⟩
  let o : Triangle T := Classical.ofNonempty
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨package_inj P conn d o,package_onto P d o⟩)).symm

theorem class_card [Nonempty T] (conn : Conn P) :
    Nat.card (Color P) * Nat.card F =
      Nat.card (Germ.Class (Rim P)) * (Nat.card (Triangle T → F) * Nat.card (EndsColor P)) := by
  letI : Fintype (Color P) := Fintype.ofFinite _
  letI : Fintype (Germ.Class (Rim P)) := Fintype.ofSurjective _ (code_surjective P)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (code P)),Nat.card_sigma,Finset.sum_mul]
  change ∑ z, Nat.card (Fiber P z) * Nat.card F = _
  simp only [fiber_card P conn,Finset.sum_const,Finset.card_univ,smul_eq_mul,Parameter,Nat.card_prod]
  rw [Nat.card_eq_fintype_card (α := Germ.Class (Rim P))]

end CFMPA.Descent.Link
