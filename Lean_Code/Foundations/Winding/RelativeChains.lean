import Lean_Code.Foundations.Winding.Homology

/-! R1 §2. Relative cycles are kept as alternating coefficient arrays.
The boundary is the sum in the third coordinate. -/
noncomputable section
namespace CFMP7.Winding.Relative
open Ball Finset
open scoped Classical
variable {V : Type} {D : Ball.Complex V} {v : Tet V}

abbrev Two (V : Type) := V → V → V → ℝ

structure Alt (A : Two V) : Prop where
  cycle : ∀ x y z, A x y z = A y z x
  swap : ∀ x y z, A x y z = -A y x z

def Supported (A : Two V) (P : V → V → V → Prop) : Prop :=
  ∀ x y z, A x y z ≠ 0 → P x y z

def off (v : Tet V) (P : V → V → V → Prop) (x y z : V) :=
  away v x ∧ away v y ∧ away v z ∧ P x y z

private def unitFace (x y z : V) : Two V := fun i j k =>
  (if i = x ∧ j = y ∧ k = z then 1 else 0) +
  (if i = y ∧ j = z ∧ k = x then 1 else 0) +
  (if i = z ∧ j = x ∧ k = y then 1 else 0) -
  (if i = y ∧ j = x ∧ k = z then 1 else 0) -
  (if i = z ∧ j = y ∧ k = x then 1 else 0) -
  (if i = x ∧ j = z ∧ k = y then 1 else 0)

private theorem alt_unit (x y z : V) : Alt (unitFace x y z) := by
  constructor <;> intro i j k <;> unfold unitFace <;>
    simp only [and_left_comm,and_comm] <;> ring

private theorem unit_support {x y z : V} (hx : away v x) (hy : away v y) (hz : away v z)
    (hf : face D x y z) : Supported (unitFace x y z) (off v (face D)) := by
  intro i j k h
  unfold unitFace at h
  split_ifs at h <;> first | norm_num at h; done | skip
  all_goals
    obtain ⟨rfl,rfl,rfl⟩ := ‹_ ∧ _ ∧ _›
    obtain ⟨xy,xz,yz,t,ht,⟨a,b⟩,c⟩ := hf
    exact ⟨by assumption,by assumption,by assumption,by first | assumption | exact Ne.symm (by assumption),
      by first | assumption | exact Ne.symm (by assumption),
      by first | assumption | exact Ne.symm (by assumption),t,ht,⟨by assumption,by assumption⟩,
      by assumption⟩

variable [Fintype V]

def Gives (A : Two V) (e : Chains V) := ∀ i j, (∑ k, A i j k) = e (i,j)

private theorem gives_unit (x y z : V) : Gives (unitFace x y z) (triangle x y z) := by
  intro i j
  simp [unitFace, triangle, directed, Finsupp.single_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib,ite_and, Finset.sum_ite_irrel,eq_comm]
  ring

theorem exists_chain {e : Chains V} (he : e ∈ boundaries (face D) v) :
    ∃ A : Two V, Alt A ∧ Supported A (off v (face D)) ∧ Gives A e := by
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨x,y,z,hx,hy,hz,hf,rfl⟩ := he
    exact ⟨_,alt_unit x y z,unit_support hx hy hz hf,gives_unit _ _ _⟩
  | zero =>
    exact ⟨0,⟨fun _ _ _ => rfl,by simp⟩,by simp [Supported],by simp [Gives]⟩
  | add a b _ _ ha hb =>
    obtain ⟨X,hx,hxs,hxg⟩ := ha
    obtain ⟨Y,hy,hys,hyg⟩ := hb
    refine ⟨X+Y,⟨fun i j k => congrArg₂ (· + ·) (hx.cycle i j k) (hy.cycle i j k),?_⟩,?_,?_⟩
    · intro i j k
      simp only [Pi.add_apply, hx.swap i j k, hy.swap i j k, neg_add]
    · intro i j k h
      by_cases he : X i j k = 0
      · exact hys i j k (by simpa [he] using h)
      exact hxs i j k he
    · intro i j
      simp [Finset.sum_add_distrib,hxg i j,hyg i j]
  | smul a b _ ih =>
    obtain ⟨X,hx,hxs,hxg⟩ := ih
    refine ⟨a • X,⟨fun i j k => congrArg (a • ·) (hx.cycle i j k),?_⟩,?_,?_⟩
    · intro i j k
      simp only [Pi.smul_apply,hx.swap i j k,smul_neg]
    · intro i j k h
      exact hxs i j k (fun he => h (by simp [he]))
    · intro i j
      simp [← Finset.mul_sum,hxg i j]

private theorem eval_total {A : Two V} (ha : Alt A) (i j : V) :
    (∑ x, ∑ y, ∑ z, A x y z • triangle x y z : Chains V) (i,j) =
      6 * ∑ z, A i j z := by
  simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, triangle,
    directed,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.single_apply, Prod.mk.injEq,
    mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [ite_and,Finset.sum_ite_irrel]
  have h1 (z) : A j i z = -A i j z := ha.swap j i z
  have h2 (z) : A j z i = A i j z := (ha.cycle i j z).symm
  have h3 (z) : A i z j = -A i j z := (ha.cycle j i z).symm.trans (h1 z)
  have h4 (z) : A z j i = -A i j z := (ha.cycle z j i).trans (h1 z)
  have h5 (z) : A z i j = A i j z := ha.cycle z i j
  simp only [h1,h2,h3,h4,h5,Finset.sum_neg_distrib]
  ring

theorem mem_boundaries {A : Two V} {e : Chains V} {P : V → V → V → Prop}
    (ha : Alt A) (hs : Supported A (off v P)) (hg : Gives A e) :
    e ∈ boundaries P v := by
  have he : (∑ x, ∑ y, ∑ z, A x y z • triangle x y z : Chains V) = (6 : ℝ) • e := by
    ext ⟨i,j⟩
    rw [eval_total ha, hg i j]
    rfl
  have hm : (6 : ℝ) • e ∈ boundaries P v := by
    rw [← he]
    refine Submodule.sum_mem _ (fun x _ => Submodule.sum_mem _ (fun y _ =>
      Submodule.sum_mem _ (fun z _ => ?_)))
    by_cases h : A x y z = 0
    · simp [h]
    obtain ⟨hx,hy,hz,hf⟩ := hs x y z h
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,y,z,hx,hy,hz,hf,rfl⟩)
  simpa [inv_smul_smul₀ (by norm_num : (6 : ℝ) ≠ 0)] using
    (boundaries P v).smul_mem (6 : ℝ)⁻¹ hm

omit [Fintype V] in
theorem rim_support {e : Chains V} (he : e ∈ rimChains D v) {i j : V} (h : ¬rim D i j) :
    e (i,j) = 0 := by
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨x,y,_,_,⟨z,hz⟩,rfl⟩ := he
    have h1 : (x,y) ≠ (i,j) := by
      rintro e
      cases e
      exact h ⟨z,hz⟩
    have h2 : (y,x) ≠ (i,j) := by
      rintro e
      cases e
      apply h
      refine ⟨z,?_⟩
      unfold outer face contains at hz ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hz ⊢
      exact hz
    simp only [directed,Finsupp.sub_apply,Finsupp.single_apply,if_neg h1,if_neg h2,sub_zero]
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1,h2]
  | smul _ _ _ h1 => simp [h1]
end CFMP7.Winding.Relative
