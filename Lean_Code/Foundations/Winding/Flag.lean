import Lean_Code.Foundations.Winding.CutFrame

/-! A generic affine height on the projection away from a vertex.
Spacelike separation excludes coincidence of two projected points. -/
namespace CFMP7.Winding.Cut
open Ball Spec Filter
open scoped Classical Topology
noncomputable section

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {u : V}

def flat (x : V4) : V4 →ₗ[ℝ] V4 where
  toFun w := w - lorentz x w • x
  map_add' a b := by
    have e : lorentz x (a+b) = lorentz x a + lorentz x b := by simp [lorentz]; ring
    rw [e,add_smul]
    abel
  map_smul' c w := by
    have e : lorentz x (c • w) = c * lorentz x w := by simp [lorentz]; ring
    rw [e,RingHom.id_apply,smul_sub,smul_smul]

theorem weight_pos (hp : Representative D p) (a : V) (ha : a ≠ u) :
    0 < weight p u (normal (p a)) := by
  have pos (i : V) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  have hh := X_ge hp ha.symm
  unfold X at hh
  change 0 < normal (p a) 0 - normal (p u) 0 * lorentz (normal (p u)) (normal (p a))
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (pos u) (by linarith)).trans (pos a))

def point (p : V → V3) (u a : V) :=
  (weight p u (normal (p a)))⁻¹ • flat (normal (p u)) (normal (p a))

theorem point_inj (hp : Representative D p) (u : V) :
    Set.InjOn (point p u) {i | i ≠ u} := by
  intro i hi j hj e
  by_contra hn
  change i ≠ j at hn
  let n (a) := normal (p a)
  let r (a) := (weight p u (n a))⁻¹
  have hr : 0 < r i := inv_pos.mpr (weight_pos hp _ hi)
  have hs : 0 < r j := inv_pos.mpr (weight_pos hp _ hj)
  have aux (a b) : lorentz (n a) (point p u b) =
      r b * (lorentz (n a) (n b) - lorentz (n u) (n b) * lorentz (n a) (n u)) := by
    change lorentz (n a) (r b • (n b - lorentz (n u) (n b) • n u)) = _
    simp [lorentz]; ring
  have hi' := congrArg (lorentz (n i)) e
  have hj' := congrArg (lorentz (n j)) e
  have hunit (k) : lorentz (n k) (n k) = 1 := normal_unit (hp.1 _)
  rw [aux,aux,hunit] at hi' hj'
  have neg (a b) (h : a ≠ b) : lorentz (n a) (n b) < 0 := by
    have hh := X_ge hp h
    change 1 ≤ -lorentz (n a) (n b) at hh
    linarith
  let α := r i * lorentz (n u) (n i) - r j * lorentz (n u) (n j)
  have ha : α * lorentz (n i) (n u) > 0 := by
    unfold α
    linarith only [hi',hr,mul_neg_of_pos_of_neg hs (neg _ _ hn)]
  have hb : α * lorentz (n j) (n u) < 0 := by
    unfold α
    linarith only [hj',hs,mul_neg_of_pos_of_neg hr (neg _ _ hn.symm)]
  exact hb.not_ge (mul_nonneg_of_nonpos_of_nonpos
    (neg_of_mul_pos_left ha (neg _ _ hi).le).le (neg _ _ hj).le)

theorem generic_sep [Fintype V] (f : V → V4) (s : Set V) (hf : Set.InjOn f s) :
    ∃ J : V4 →ₗ[ℝ] ℝ, Set.InjOn (fun i => J (f i)) s := by
  let I := {e : V × V // e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2}
  have aux (S : Finset I) : ∃ J : V4 →ₗ[ℝ] ℝ, ∀ e ∈ S, J (f e.val.1) ≠ J (f e.val.2) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert e S _ ih =>
      obtain ⟨J,hJ⟩ := ih
      by_cases h : J (f e.val.1) ≠ J (f e.val.2)
      · exact ⟨J,by simpa [h] using hJ⟩
      push Not at h
      have hne : f e.val.1 ≠ f e.val.2 := fun he => e.2.2.2 (hf e.2.1 e.2.2.1 he)
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      let g (r : ℝ) := J + r • (LinearMap.proj i : V4 →ₗ[ℝ] ℝ)
      have hS : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b : ↥S, g r (f b.val.val.1) ≠ g r (f b.val.val.2) := by
        apply eventually_all.mpr
        intro b
        have hc (w : V4) : Continuous (fun r => g r w) := by simp [g]; fun_prop
        have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), g r (f b.val.val.1) - g r (f b.val.val.2) ≠ 0 :=
          ((hc _).sub (hc _)).continuousWithinAt
          (isOpen_compl_singleton.mem_nhds (show g 0 (f b.val.val.1) - g 0 (f b.val.val.2) ≠ 0 by
            simpa [g] using sub_ne_zero.mpr (hJ _ b.2)))
        exact hev.mono (fun _ hh => sub_ne_zero.mp hh)
      obtain ⟨r,hr,hrS⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and hS).exists
      refine ⟨g r,?_⟩
      rw [Finset.forall_mem_insert]
      refine ⟨?_,fun b hb => hrS ⟨b,hb⟩⟩
      simp [g,h,hr.ne',hi]
  obtain ⟨J,hJ⟩ := aux Finset.univ
  exact ⟨J,fun a ha b hb he => by
    by_contra hn
    exact hJ ⟨(a,b),ha,hb,hn⟩ (Finset.mem_univ _) he⟩

theorem flag_exists [Fintype V] (hp : Representative D p) (u : V) :
    ∃ h, Nonempty (Flag p u h) := by
  obtain ⟨J,hJ⟩ := generic_sep _ _ (point_inj hp u)
  refine ⟨_,⟨⟨weight p u,J.comp (flat (normal (p u))),?_,?_,weight_pos hp,?_,hJ⟩⟩⟩
  · change height _ _ _ = _
    rw [height,normal_unit (hp.1 _)]
    ring
  · simp [flat,normal_unit (hp.1 _)]
  · intro i hi
    simp only [point,map_smul,smul_eq_mul,LinearMap.comp_apply]
    have hn := weight_pos hp i hi
    field_simp

end
end CFMP7.Winding.Cut

