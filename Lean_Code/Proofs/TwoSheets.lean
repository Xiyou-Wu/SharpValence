import Lean_Code.Proofs.Sequence

/-! R2 §9. The orientation cover of a connected nonorientable pairing
is connected. Both the marked measure and the size of any pulled-back
competitor double, with no orientability assumption on the competitor. -/
noncomputable section
namespace CFMPA.Complexity
open CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Volume CFMPA.Oct CFMPA.Cover
open Relation Equiv

variable {T : Type} (P : Pairing T)
theorem connected_lift (conn : FaceConnected P) (o : ¬ Orientable P) :
    FaceConnected (Cover.Q P) := by
  intro a b
  let r := fun v w => ∃ i, (Cover.Q P).mate v i = w
  let R (t : T) (s : ℤˣ) := ReflTransGen r a (t,s)
  have he (t : T) : ∃ s, R t s := by
    induction conn a.1 t with
    | refl => exact ⟨a.2,ReflTransGen.refl⟩
    | tail _ h ih =>
      obtain ⟨i,rfl⟩ := h
      obtain ⟨s,hs⟩ := ih
      exact ⟨_,ReflTransGen.tail hs ⟨i,rfl⟩⟩
  have two : ∃ t, ∀ s, R t s := by
    by_contra! h
    choose ε hε using he
    apply o
    apply (orientable_iff_faceSigns P).mpr
    refine ⟨ε,fun t i => ?_⟩
    have hu : R (P.mate t i) (-ε t * (Perm.sign (P.label t i))⁻¹) :=
      ReflTransGen.tail (hε t) ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := h (P.mate t i)
    have h₁ := Int.units_ne_iff_eq_neg.mp (show ε (P.mate t i) ≠ z from
      fun e => hz (e ▸ hε _))
    have h₂ := Int.units_ne_iff_eq_neg.mp (show -ε t * (Perm.sign (P.label t i))⁻¹ ≠ z from
      fun e => hz (e ▸ hu))
    rw [h₁.trans h₂.symm,inv_mul_cancel_right]
  obtain ⟨t,ht⟩ := two
  have H (u : T) : ∀ s, R u s := by
    induction conn t u with
    | refl => exact ht
    | @tail v w _ h ih =>
      obtain ⟨i,rfl⟩ := h
      intro s
      refine ReflTransGen.tail (ih (-s * Perm.sign (P.label v i))) ⟨i,?_⟩
      exact Prod.ext rfl (by change -(-s * _) * _⁻¹ = s; rw [← neg_mul,neg_neg,mul_inv_cancel_right])
  exact H b.1 b.2

variable [Fintype T]

theorem volume_double (L : Edge P → ℝ) :
    physical (Cover.Q P) (L ∘ Cover.proj P) = 2 * physical P L := by
  have ht (t : T) (s : ℤˣ) :
      Global.pull (Cover.Q P) (L ∘ Cover.proj P) (t,s) = Global.pull P L t := rfl
  rw [physical,Fintype.sum_prod_type,physical]
  simp only [ht,Finset.sum_const,Finset.card_univ,show Fintype.card ℤˣ = 2 by decide,
    nsmul_eq_mul,Nat.cast_ofNat,Finset.mul_sum]

variable [Nonempty T]

theorem geometry_double (hn : Review.NoReturn P) (sev : Seven P) {L : Edge P → ℝ}
    (g : Geometry P L) : Geometry (Cover.Q P) (L ∘ Cover.proj P) := by
  have hf := noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp hn)
  have he : Closed (Cover.Q P) (Real.cosh ∘ (L ∘ Cover.proj P)) :=
    ((Descent.projection P hf).closed_iff (X := Real.cosh ∘ L)).mpr g.2.choose
  obtain ⟨K,hK⟩ := orientable_exists (Cover.Q P) (Cover.orientable P) (Cover.seven P sev)
  have h := rigidity (Cover.Q P) hK
    (show Equations (Cover.Q P) (L ∘ Cover.proj P) from ⟨fun _ => g.1 _,he.turns⟩)
  rwa [h]

theorem reduce_bound
    (ub : ∀ {V W : Type} [Fintype V] [Nonempty V] [Fintype W]
      (R : Pairing V) (S : Pairing W), FaceConnected R → Orientable R → Seven R →
      ∀ {K : Edge R → ℝ}, Geometry R K → Same R S → physical R K ≤ Fintype.card W * v8)
    {U : Type} [Fintype U] (Q : Pairing U)
    (conn : FaceConnected P) (hn : Review.NoReturn P) (sev : Seven P)
    {L : Edge P → ℝ} (g : Geometry P L) (s : Same P Q)
    (lift : ∃ Q' : Pairing (U × Bool), Same (Cover.Q P) Q') :
    physical P L ≤ Fintype.card U * v8 := by
  by_cases o : Orientable P
  · exact ub P Q conn o sev g s
  obtain ⟨Q',s'⟩ := lift
  have h := ub (Cover.Q P) Q' (connected_lift P conn o) (Cover.orientable P)
    (Cover.seven P sev) (geometry_double P hn sev g) s'
  rw [volume_double,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h]
end CFMPA.Complexity
