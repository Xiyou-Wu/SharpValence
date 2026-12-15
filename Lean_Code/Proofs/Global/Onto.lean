import Lean_Code.Proofs.Global.Compactify
import Lean_Code.Proofs.Brouwer

/-! A continuous map of the wall region with bounded displacement and
preserving every boundary plane is onto. The map need not be injective. -/
noncomputable section
namespace CFMPA.Chamber
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Real
open scoped Classical
variable {I : Type} {n : I → V4}

theorem inward {K : Set Brouwer.E} (hc : Convex ℝ K) (hk : IsCompact K)
    (hn : K.Nonempty) {g : Brouwer.E → Brouwer.E} (hg : ContinuousOn g K)
    (h : ∀ x ∈ K, ∃ t : ℝ, 0 < t ∧ x + t • g x ∈ K) : ∃ x ∈ K, g x = 0 := by
  obtain ⟨p,hp,hm,_,hr⟩ := Brouwer.project hc hk hn
  obtain ⟨x,hx,he⟩ := Brouwer.fixed hc hk hn (f := fun x => p (x + g x))
    (hp.comp_continuousOn (continuousOn_id.add hg)) (fun _ _ => hm _)
  obtain ⟨t,ht,hs⟩ := h x hx
  have hh := hr (x + g x) _ hs
  rw [he,add_sub_cancel_left,add_sub_cancel_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hh
  exact ⟨x,hx,norm_eq_zero.mp (by nlinarith [nonpos_of_mul_nonpos_right hh ht])⟩

theorem reach {K : Set Space} (hc : Convex ℝ K) (hk : IsCompact K)
    {f : Space → Space} (hf : ContinuousOn f K)
    (y : Space) (hy : y ∈ K) (h : ∀ x ∈ K, ∃ t : ℝ, 0 < t ∧ x + t • (y - f x) ∈ K) :
    ∃ x ∈ K, f x = y := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let g (z : Brouwer.E) := e (y - f (e.symm z))
  have hg : ContinuousOn g (e '' K) :=
    e.continuous.comp_continuousOn (continuousOn_const.sub (hf.comp e.symm.continuous.continuousOn
      (by rintro _ ⟨x,hx,rfl⟩; simpa using hx)))
  have ht : ∀ z ∈ e '' K, ∃ t : ℝ, 0 < t ∧ z + t • g z ∈ e '' K := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hz⟩ := h x hx
    refine ⟨t,ht,_,hz,?_⟩
    simp [g]
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := inward (hc.linear_image e.toLinearEquiv.toLinearMap)
    (hk.image e.continuous) ⟨_,y,hy,rfl⟩ hg ht
  exact ⟨x,hx,e.injective (sub_eq_zero.mp (show e y - e (f x) = 0 by simpa [g] using he)).symm⟩

theorem onto (hn : WallNormals n) (f : wallRegion n → wallRegion n) (hf : Continuous f)
    (hw : ∀ x i, lorentz x.val.val (n i) = 0 → lorentz (f x).val.val (n i) = 0)
    {C : ℝ} (hc : 1 ≤ C) (h : ∀ x, -lorentz x.val.val (f x).val.val ≤ C) :
    Function.Surjective f := by
  intro y
  have hy : klein y.val ∈ K n := subset_closure ⟨_,y.property,rfl⟩
  have hh : ∀ x ∈ K n, ∃ t : ℝ, 0 < t ∧ x + t • (klein y.val - extension f x) ∈ K n := by
    intro x _
    by_cases h : x ∈ klein '' wallRegion n
    · obtain ⟨p,hp,rfl⟩ := h
      rw [finite_value f ⟨p,hp⟩]
      exact forward hn ⟨p,hp⟩ _ hy (hw _)
    · exact ⟨1,one_pos,by simpa [extension,h] using hy⟩
  obtain ⟨x,_,he⟩ := reach (convex_K n) (compact_K n) (extension_cont _ hf hc h) _ hy hh
  by_cases hx : x ∈ klein '' wallRegion n
  · obtain ⟨p,hp,rfl⟩ := hx
    rw [finite_value f ⟨p,hp⟩] at he
    exact ⟨⟨p,hp⟩,Subtype.ext (klein_inj he)⟩
  rw [extension,dif_neg hx] at he
  exact (hx ⟨_,y.property,he.symm⟩).elim

end CFMPA.Chamber
