import Lean_Code.Proofs.Family.Vertex
import Lean_Code.Proofs.Descent.Incidence
import Lean_Code.Interfaces.Ends

/-! R2 §11. A function constant on corners of the linked vertex
is precisely a function of oriented germs of global edges. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ CFMP7.Spec CFMPA.Review
open scoped Classical
variable {T : Type} (P : Pairing T)

abbrev Ends := Σ e : Edge P, ↥(poles P e)

def endAt (u : Occ T) : Ends P :=
  ⟨read P (u.1.1,Glue.index u.1.2 u.2.val),pole P u.1.1 u.1.2 u.2.val,by
    rw [poles_read _ _ _ _ u.2.property.symm,polePair]
    exact Finset.mem_insert_self _ _⟩

theorem end_ext {x y : Ends P} (he : x.1 = y.1) (hp : x.2.val = y.2.val) : x = y := by
  obtain ⟨a,p⟩ := x
  obtain ⟨b,q⟩ := y
  change a = b at he
  subst b
  rw [show p = q from Subtype.ext hp]

theorem end_onto : Function.Surjective (endAt P) := by
  rintro ⟨e,x,hx⟩
  obtain ⟨⟨t,s⟩,rfl⟩ := onto P e
  have H : ∀ s, (Slot.endpoints s).1 ≠ (Slot.endpoints s).2 ∧
      Glue.index (Slot.endpoints s).1 (Slot.endpoints s).2 = s := by decide
  change x ∈ polePair P t (Slot.endpoints s).1 (Slot.endpoints s).2 at hx
  simp only [polePair,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨mark t _ _ (H s).1.symm,end_ext P
      (congrArg (fun i => read P (t,i)) (H s).2) rfl⟩
  · exact ⟨mark t _ _ (H s).1,end_ext P
      (congrArg (fun i => read P (t,i)) ((Glue.index_symm _ _).trans (H s).2)) rfl⟩

def vertexPull (f : Ends P → F) : {c : Occ T → F // AtVertex P c} :=
  ⟨f ∘ endAt P,by
    intro t i l li j ji jl
    apply congrArg f
    exact end_ext P (Quot.sound (.face t l i j li.symm jl ji.symm))
      (Quot.sound (.face t l i j li.symm jl ji.symm))⟩

theorem vertex_bij : Function.Bijective (vertexPull P) := by
  constructor
  · intro f g h
    funext x
    obtain ⟨u,rfl⟩ := end_onto P x
    exact congrFun (congrArg Subtype.val h) u
  · rintro ⟨c,hc⟩
    let f : Quot (Cross P) → F := Quot.lift
      (fun p => if h : p.2.2 ≠ p.2.1 then c (mark p.1 p.2.1 p.2.2 h) else 0)
      (by
        rintro _ _ ⟨t,l,i,j,il,jl,ij⟩
        simp only [dif_pos ij.symm,dif_pos ((P.label t l).injective.ne ij.symm)]
        exact hc t i l il.symm j ij.symm jl)
    refine ⟨fun x => f x.2.val,Subtype.ext ?_⟩
    funext u
    change (if h : u.2.val ≠ u.1.2 then c (mark u.1.1 u.1.2 u.2.val h) else 0) = c u
    rw [dif_pos u.2.property]
    rfl

theorem vertex_card [Fintype T] (h : NoReturn P) :
    Nat.card {c : Occ T → F // AtVertex P c} = 2^(2*Nat.card (Edge P)) := by
  letI : Fintype (Edge P) := Fintype.ofSurjective _ (onto P)
  have he := (noReturn_iff_two_poles P).mp h
  rw [← Nat.card_congr (Equiv.ofBijective _ (vertex_bij P)),Nat.card_fun]
  have hF : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  rw [hF,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_coe,he,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

theorem family_conn {n : ℕ} [NeZero n] (w : Family.Word n) : Conn (Family.pairing w) := by
  intro f hf u v
  let g : CFMP7.Combinatorics.Vertex (Family.flags w) → F :=
    Quot.lift f (by
      rintro _ _ ⟨⟨t,l⟩,i,ne⟩
      exact hf t i l ne.symm)
  exact congrArg g ((Family.single_vertex w).elim
    (Quot.mk _ u) (Quot.mk _ v))

end CFMPA.Descent.Link
