import Lean_Code.Foundations.Winding.RelativeIncidence

/-! R1 §2. Use relative second homology in place of a generator of a
twice-punctured sphere. The tetrahedral potential is normalized at a
single block containing both punctures. It then vanishes in both stars. -/
noncomputable section
namespace CFMP7.Winding.Relative
open Ball Finset
open scoped Classical
variable {V : Type} {D : Ball.Complex V} {v : Tet V}

/-- Dual adjacency through a triangular face containing the specified point. -/
def Adj (D : Ball.Complex V) (x : V) (t u : Tet V) : Prop :=
  t ∈ D.blocks ∧ u ∈ D.blocks ∧ ∃ y z, oriented t x y z ∧ oriented u y x z

def StarPaths (D : Ball.Complex V) : Prop :=
  ∀ x t u, t ∈ D.blocks → u ∈ D.blocks → x ∈ Set.range t → x ∈ Set.range u →
    Relation.ReflTransGen (Adj D x) t u

/-- A dual cocycle is the gradient of a real function on tetrahedra. -/
def Potential (D : Ball.Complex V) (A : Two V) (f : Tet V → ℝ) : Prop :=
  ∀ t ∈ D.blocks, ∀ u ∈ D.blocks, ∀ x y z,
    oriented t x y z → oriented u y x z → A x y z = f t - f u

def Exact [Fintype V] (D : Ball.Complex V) : Prop :=
  ∀ A : Two V, Alt A → Supported A (face D) →
    (∀ x y, ¬rim D x y → ∑ z, A x y z = 0) → ∃ f, Potential D A f

theorem on_star {A : Two V} {f : Tet V → ℝ} (hf : Potential D A f)
    (hs : Supported A (off v (face D))) {x : V} (hx : ¬away v x) {t u : Tet V}
    (h : Relation.ReflTransGen (Adj D x) t u) : f t = f u := by
  induction h with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨ha,hb,y,z,h₁,h₂⟩ := hab
    apply ih.trans
    have e : A x y z = 0 := by
      by_contra hn
      exact hx (hs x y z hn).1
    rw [hf _ ha _ hb _ _ _ h₁ h₂] at e
    exact sub_eq_zero.mp e

theorem normalize {A : Two V} {f : Tet V → ℝ} (hf : Potential D A f)
    (hs : Supported A (off v (face D))) (hp : StarPaths D) {t : Tet V}
    (ht : t ∈ D.blocks) (hv : contains t (v 0) (v 1)) :
    ∃ g, Potential D A g ∧ ∀ u ∈ D.blocks, g u ≠ 0 → ∀ x ∈ Set.range u, away v x := by
  let g (u : Tet V) := f u - f t
  refine ⟨g,?_,?_⟩
  · intro a ha b hb x y z h₁ h₂
    rw [hf _ ha _ hb _ _ _ h₁ h₂]
    unfold g
    ring
  · intro u hu he x hx
    by_contra h
    have hxt : x ∈ Set.range t := by
      unfold away at h
      by_cases h0 : x = v 0
      · exact h0.symm ▸ hv.1
      have h1 : x = v 1 := by tauto
      exact h1.symm ▸ hv.2
    exact he (sub_eq_zero.mpr (on_star hf hs h (hp x u t hu ht hx hxt)))

variable [Fintype V]

theorem cancel_interior (hq : Qualified D)
    {A : Two V} {g : Tet V → ℝ} (hf : Potential D A g)
    (hs : Supported A (off v (face D))) (hg : ∀ u ∈ D.blocks, g u ≠ 0 →
      ∀ x ∈ Set.range u, away v x) :
    Supported (A - incidence D g) (off v (outer D)) := by
  intro x y z hn
  have hc : off v (face D) x y z := by
    by_cases h : A x y z = 0
    · have h' : incidence D g x y z ≠ 0 := fun he => hn (by simp [h,he])
      obtain ⟨t,ht,ho,he⟩ := incidence_mem h'
      have H := hg _ ht he
      rcases ho with ho|ho
      · have hh := oriented_face ht ho
        obtain ⟨σ,_,hx,hy,hz⟩ := ho
        exact ⟨H _ ⟨_,hx⟩,H _ ⟨_,hy⟩,H _ ⟨_,hz⟩,hh⟩
      · have hh := oriented_face ht ho
        obtain ⟨σ,_,hy,hx,hz⟩ := ho
        refine ⟨H _ ⟨_,hx⟩,H _ ⟨_,hy⟩,H _ ⟨_,hz⟩,?_⟩
        unfold face contains at hh ⊢
        simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hh ⊢
        exact hh
    exact hs x y z h
  obtain ⟨hx,hy,hz,hf'⟩ := hc
  refine ⟨hx,hy,hz,?_⟩
  by_contra ho
  obtain ⟨a,ha,oa⟩ := inner_oriented hq hf' ho
  have hb : face D y x z ∧ ¬outer D y x z := by
    constructor
    · unfold face contains at hf' ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hf' ⊢
      exact hf'
    · unfold outer face contains at ho ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
      exact ho
  obtain ⟨b,hb,ob⟩ := inner_oriented hq hb.1 hb.2
  apply hn
  simp only [Pi.sub_apply,incidence,incidence_value hq ha oa,incidence_value hq hb ob,
    hf _ ha _ hb _ _ _ oa ob,sub_self]

theorem injection (hq : Qualified D) (hp : StarPaths D) (he : Exact D)
    {t : Tet V} (ht : t ∈ D.blocks) (hv : contains t (v 0) (v 1)) :
    BoundaryInjection D v := by
  intro e h
  obtain ⟨A,ha,hs,hg⟩ := exists_chain (show e ∈ boundaries (face D) v from h.2)
  obtain ⟨f,hf⟩ := he A ha (fun x y z hh => (hs _ _ _ hh).2.2.2)
    (fun x y hn => (hg x y).trans (rim_support h.1 hn))
  obtain ⟨g,hg',hz⟩ := normalize hf hs hp ht hv
  refine mem_boundaries ?_ (cancel_interior hq hg' hs hz) ?_
  · constructor
    · intro x y z
      exact congrArg₂ (· - ·) (ha.cycle x y z) ((incidence_alt (D := D) g).cycle x y z)
    · intro x y z
      simp only [Pi.sub_apply,ha.swap x y z,(incidence_alt (D := D) g).swap x y z]
      ring
  · intro x y
    simp only [Pi.sub_apply,sum_sub_distrib,hg x y,incidence_zero,sub_zero]

theorem cochain {n : V → Spec.V4} (hq : Qualified D) (hp : StarPaths D) (he : Exact D)
    {t : Tet V} (ht : t ∈ D.blocks) (hv : contains t (v 0) (v 1))
    (hh : HalfPlanes D v n) : Nonempty (Cochain D v n) :=
  cochain_of_halfPlanes (injection hq hp he ht hv) hh

end CFMP7.Winding.Relative
