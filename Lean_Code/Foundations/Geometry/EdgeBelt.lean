import Lean_Code.Foundations.Geometry.EdgeAngles
import Lean_Code.Foundations.Geometry.EdgeSlice
import Lean_Code.Foundations.Geometry.QuotientPatch

noncomputable section
namespace CFMP7.Frame.Edge
open Realization Hyperbolic Spec Real Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram} {k : ℕ}

structure Belt (c : Compatible P G) (o : ∀ t, Ordinary (G t)) (t : Fin k → T)
    (τ : Fin k → Equiv.Perm Idx) (x : ∀ i, Body (G (t i)) (o (t i))) : Prop where
  axial : ∀ i, axis (τ i) (x i).pt.val
  distinct : Function.Injective (fun i => rawPoint G (x i))
  mate : ∀ i j, Follows i j → P.mate (t i) (τ i 2) = t j
  zero : ∀ i j, Follows i j → τ j 0 = P.label (t i) (τ i 2) (τ i 0)
  one : ∀ i j, Follows i j → τ j 1 = P.label (t i) (τ i 2) (τ i 1)
  two : ∀ i j, Follows i j → τ j 2 = P.label (t i) (τ i 2) (τ i 3)
  three : ∀ i j, Follows i j → τ j 3 = P.label (t i) (τ i 2) (τ i 2)
  across : ∀ i j, Follows i j → (x j).pt.val = move (P.label (t i) (τ i 2)) (x i).pt.val
  sum : ∑ i, width (G (t i)) (τ i) = 2*π

variable {c : Compatible P G} {o : ∀ t, Ordinary (G t)} {t : Fin k → T}
  {τ : Fin k → Equiv.Perm Idx} {x : ∀ i, Body (G (t i)) (o (t i))}
  {i j : Fin k} {R : V4 ≃ₗ[ℝ] V4} {r : ℝ}

theorem Follows.all {Q : Fin k → Prop} (step : ∀ a b, Follows a b → Q a → Q b)
    (hi : Q i) (j : Fin k) : Q j := by
  have up (a b : Fin k) (hle : a ≤ b) (ha : Q a) : Q b := by
    suffices ∀ n : ℕ, ∀ h : a.val + n < k, Q ⟨a.val+n,h⟩ by
      have hh := this (b.val - a.val) (by omega)
      exact (show (⟨a.val + (b.val - a.val),by omega⟩ : Fin k) = b from
        Fin.ext (by change a.val + (b.val-a.val) = b.val; omega)) ▸ hh
    intro n
    induction n with
    | zero => intro h; exact ha
    | succ n ih =>
      intro h
      exact step _ _ (.inl rfl) (ih (by omega))
  have hk := i.isLt
  let m : Fin k := ⟨k-1,by omega⟩
  let a : Fin k := ⟨0,by omega⟩
  exact up a j (by change 0 ≤ j.val; omega)
    (step m a (.inr ⟨by change k-1+1 = k; omega,rfl⟩)
      (up i m (by change i.val ≤ k-1; omega) hi))

theorem Follows.has_next (i : Fin k) : ∃ j, Follows i j := by
  by_cases h : i.val + 1 < k
  · exact ⟨⟨_,h⟩,.inl rfl⟩
  · exact ⟨⟨0,by omega⟩,.inr ⟨by omega,rfl⟩⟩

theorem Follows.has_prev (i : Fin k) : ∃ j, Follows j i := by
  by_cases h : i.val = 0
  · exact ⟨⟨k-1,by omega⟩,.inr ⟨by change k-1+1 = k; omega,h⟩⟩
  · exact ⟨⟨i.val-1,by omega⟩,.inl (by change i.val-1+1 = i.val; omega)⟩

namespace Belt

def angles (G : T → Realization.Gram) (t : Fin k → T) (τ : Fin k → Equiv.Perm Idx) :=
  fun i => width (G (t i)) (τ i)

def localMap (o : ∀ t, Ordinary (G t)) (t : Fin k → T) (τ : Fin k → Equiv.Perm Idx)
    (R : V4 ≃ₗ[ℝ] V4) (i : Fin k) :=
  chart (o (t i)) (τ i) (start (angles G t τ) i) R

variable (b : Belt c o t τ x)

include b in
theorem turns : Turns (angles G t τ) :=
  ⟨fun i => width_mem (o (t i)) (τ i),b.sum⟩

include b in
theorem matched (e : Follows i j) :
    Matches (G (t i)) (G (t j)) (τ i 2) (P.label (t i) (τ i 2)) := by
  rw [← b.mate _ _ e]
  exact c _ _

include b in
theorem agree (e : Follows i j) (u : Vec) (hu : u (τ i 2) = 0) :
    localMap o t τ R j (move (P.label (t i) (τ i 2)) u) = localMap o t τ R i u :=
  congrArg R (radial_match _ _ (b.matched e) (b.zero _ _ e) (b.one _ _ e)
    (b.two _ _ e) (b.three _ _ e) _ _ (b.turns.next e).1 (b.turns.next e).2 u hu)

def Centered (o : ∀ t, Ordinary (G t)) (t : Fin k → T)
    (τ : Fin k → Equiv.Perm Idx) (x : ∀ i, Body (G (t i)) (o (t i)))
    (R : V4 ≃ₗ[ℝ] V4) (i : Fin k) :=
  place (localMap o t τ R i) (x i) = pole ∧
  ∀ l, row (G (t i)) (x i).pt.val l = 0 → ∀ u, localMap o t τ R i u 3 = -row (G (t i)) u l

include b in
theorem recenter (i : Fin k) : ∃ R : V4 ≃ₗ[ℝ] V4, Axial R ∧ ∀ j, Centered o t τ x R j := by
  obtain ⟨R,H,hc,hd⟩ := center (o (t i)) (τ i) (start (angles G t τ) i) (x i).pt (b.axial i)
  refine ⟨R,H,Follows.all ?_ (show Centered o t τ x R i from ⟨hc,hd⟩)⟩
  rintro a d e ⟨ha,hb⟩
  have hg (j : Fin k) (u v : Vec) :
      lorentz (localMap o t τ R j u) (localMap o t τ R j v) = form (G (t j)) u v :=
    chart_form _ _ _ H u v
  constructor
  · unfold place
    rw [b.across _ _ e,normalized_match (b.matched e) (b.agree (R := R) e) _ (b.axial a).1]
    exact ha
  · rw [b.across _ _ e]
    exact transported_cut (b.matched e) (hg a) (hg d) (b.agree e)
      (x a).pt.property (b.axial a).1 hb

end Belt
end CFMP7.Frame.Edge
