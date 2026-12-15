import Lean_Code.Proofs.Hessian.Scale
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! R2 vol:all. Each component of the formal solution is represented
by a homogeneous multivariate polynomial, allowing arbitrary labels
and repeated occurrences of the same edge. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

section
variable {E : Type} {k j : ℕ} {f g : (E → ℝ) → ℝ}
open MvPolynomial

private def Poly (k : ℕ) (F : (E → ℝ) → ℝ) :=
  ∃ p : MvPolynomial E ℝ, p.IsHomogeneous k ∧ ∀ Y, eval Y p = F Y

private theorem Poly.const (c : ℝ) : Poly (E:=E) 0 (fun _ => c) :=
  ⟨C c,isHomogeneous_C _ _,by simp⟩

private theorem Poly.coord (e : E) : Poly 1 (fun x => x e) :=
  ⟨X e,isHomogeneous_X _ _,by simp⟩

private theorem Poly.add (hf : Poly k f) (hg : Poly k g) : Poly k (fun y => f y + g y) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p+q,hp.add hq,fun y => by rw [map_add,ep,eq]⟩

private theorem Poly.mul (hf : Poly k f) (hg : Poly j g) : Poly (k+j) (fun y => f y * g y) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p*q,hp.mul hq,fun y => by rw [map_mul,ep,eq]⟩

private theorem Poly.sum {ι : Type} (s : Finset ι) (F : ι → (E → ℝ) → ℝ)
    (h : ∀ i ∈ s, Poly k (F i)) : Poly k (fun y => ∑ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,isHomogeneous_zero _ _ _,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun a ha => h a (by simp [ha]))

private theorem Poly.prod {ι : Type} (s : Finset ι) (n : ι → ℕ) (F : ι → (E → ℝ) → ℝ)
    (h : ∀ i ∈ s, Poly (n i) (F i)) :
    Poly (∑ i ∈ s, n i) (fun y => ∏ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (E:=E) 1)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun a ha => h a (by simp [ha]))

private theorem expand (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Six) ℝ)
    (v : Fin j → Six) :
    A v = ∑ r : Fin j → Fin 6, (∏ t, v t (r t)) * A (fun t => Pi.single (r t) 1) := by
  let F (t : Fin j) (i : Fin 6) : Six := v t i • (Pi.single i 1 : Six)
  have he : (fun t => ∑ i, F t i) = v := by
    ext t i
    simp [F,Finset.sum_apply,Pi.single_apply]
  calc A v = A (fun t => ∑ i, F t i) := congrArg A he.symm
       _ = _ := by
         rw [A.map_sum F]
         exact Finset.sum_congr rfl fun r _ =>
           A.map_smul_univ (fun t => v t (r t)) (fun t => Pi.single (r t) 1)

private theorem Poly.comp (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Six) ℝ)
    (n : Fin j → ℕ) (F : (E → ℝ) → Fin j → Six)
    (h : ∀ t i, Poly (n t) (fun y => F y t i)) :
    Poly (∑ t, n t) (fun y => A (F y)) := by
  conv => arg 2; ext y; rw [expand A]
  refine Poly.sum Finset.univ (fun (r : Fin j → Fin 6) y =>
    (∏ t, F y t (r t)) * A (fun t => Pi.single (r t) 1)) fun r _ => ?_
  simpa only [add_zero] using (Poly.prod Finset.univ n (fun t y => F y t (r t))
    (fun t _ => h t (r t))).mul (Poly.const (A (fun t => Pi.single (r t) 1)))

private theorem Poly.div_const (hf : Poly k f) (c : ℝ) : Poly k (fun y => f y / c) := by
  simpa only [div_eq_mul_inv,add_zero] using hf.mul (Poly.const c⁻¹)

end

variable {T : Type} [Fintype T] (P : Pairing T)
  (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ)

theorem w_polynomial (k : ℕ) (e : Edge P) :
    ∃ p : MvPolynomial (Edge P) ℝ, p.IsHomogeneous k ∧
       ∀ Y, MvPolynomial.eval Y p = w P ψ Y k e := by
  change Poly k (fun y => w P ψ y k e)
  induction k using Nat.strong_induction_on generalizing e with
  | h k ih =>
    cases k with
    | zero =>
      simp only [w_zero]
      exact Poly.const 1
    | succ k =>
      simp_rw [w_succ]
      refine Poly.sum _ (fun i y => term P ψ y (w P ψ y) i e) fun i hi => ?_
      have hl := bucket_lt hi
      let n (t : Fin i.2.1) := 1 + ((i.2.2 t).1 + (i.2.2 t).2)
      let F (s : SlotAt T) (y : Edge P → ℝ) (t : Fin i.2.1) :=
        pull P (fun a => y a * (w P ψ y (i.2.2 t).1 a * w P ψ y (i.2.2 t).2 a)) s.1
      have hp (s : SlotAt T) (t : Fin i.2.1) (j : Fin 6) :
          Poly (n t) (fun y => F s y t j) :=
        (Poly.coord (read P (s.1,j))).mul
          ((ih _ (hl.2 t).1 _).mul (ih _ (hl.2 t).2 _))
      have ht := Poly.sum (slots P e) (fun s y => ψ s.2 i.2.1 (F s y))
        (fun s _ => Poly.comp _ n _ (hp s))
      rw [← (mem_bucket.mp hi).2]
      exact (ih _ hl.1 e).mul (ht.div_const (degree P e))

end CFMPA.Volume.Series
