import Lean_Code.Foundations.Winding.PunctureLocal

/-! R2. Small opposite semicircles about an isolated zero cannot be
realized through a three-dimensional punctured neighborhood. -/
namespace CFMP7.Winding.Puncture
open Real Ball Set Filter
open scoped unitInterval Topology Classical
noncomputable section

def value (r t : ℝ) : ℂ := r * ((cos t : ℂ) + (sin t : ℂ) * Complex.I)

theorem value_ne {r : ℝ} (hr : 0 < r) (t : ℝ) : value r t ≠ 0 := by
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  intro h
  have hc := congrArg Complex.re h
  have hs := congrArg Complex.im h
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,
    Complex.zero_im,mul_zero,mul_one,sub_zero,add_zero,zero_add] at hc hs
  have he := sin_sq_add_cos_sq t
  rw [hc,hs] at he
  norm_num at he

theorem value_arg {r : ℝ} (hr : 0 < r) (t : ℝ) : ((value r t).arg : Angle) = (t : Angle) := by
  have hh := value_ne hr t
  unfold value at hh ⊢
  rw [Complex.arg_mul_coe_angle (Complex.ofReal_ne_zero.mpr hr.ne') (right_ne_zero_of_mul hh),
    Complex.arg_ofReal_of_nonneg hr.le,
    Angle.coe_zero,zero_add,← Angle.cos_coe,← Angle.sin_coe,Complex.arg_cos_add_sin_mul_I_coe_angle]

variable {X : Type} [TopologicalSpace X] {f : X → ℂ} {x : X}

theorem arc_block (e : X ≃ₜ ↥cube) (hf : Continuous f) (hz : f x = 0)
    (hn : ∀ᶠ y in 𝓝 x, y ≠ x → f y ≠ 0)
    (harc : ∀ s ∈ 𝓝 x, ∃ (r : ℝ) (u v : I → X), 0 < r ∧ Continuous u ∧ Continuous v ∧
      u 0 = v 0 ∧ u 1 = v 1 ∧ ∀ t, u t ∈ s ∧ v t ∈ s ∧
      f (u t) = value r (π*t) ∧ f (v t) = value r (-(π*t))) : False := by
  obtain ⟨s,g,hs,hg,he⟩ := local_lift e hf hn
  obtain ⟨r,u,v,hr,hu,hv,h0,h1,harc⟩ := harc s hs
  have hm (t : I) : u t ∈ s \ {x} := by
    refine ⟨(harc t).1,fun h => ?_⟩
    exact value_ne hr _ ((harc t).2.2.1.symm.trans ((congrArg f h).trans hz))
  have hk (t : I) : v t ∈ s \ {x} := by
    refine ⟨(harc t).2.1,fun h => ?_⟩
    exact value_ne hr _ ((harc t).2.2.2.symm.trans ((congrArg f h).trans hz))
  have h := lifted_swap
    ((hg.comp_continuous hu hm).sub (show Continuous (fun t : I => π*(t:ℝ)) by fun_prop))
    ((hg.comp_continuous hv hk).add (show Continuous (fun t : I => π*(t:ℝ)) by fun_prop))
    (fun t => by
      simp only [Pi.add_apply,Function.comp_apply,Angle.coe_sub,Angle.coe_add,
        he _ (hm t),he _ (hk t),(harc t).2.2.1,(harc t).2.2.2,value_arg hr,Angle.coe_neg]
      abel) 0 (by simp [h0])
  have hh := congrFun h 1
  simp [h1] at hh
  linarith only [hh,pi_pos]

theorem near_arcs {H : I × I → X} (hc : Continuous H) (h0 : ∀ t, H (0,t) = x)
    {s : Set X} (hs : s ∈ 𝓝 x) : ∀ᶠ u in 𝓝 (0:I), ∀ t, H (u,t) ∈ s := by
  obtain ⟨O,hO,ho,hx⟩ := mem_nhds_iff.mp hs
  have h : ({0} : Set I) ×ˢ (Set.univ : Set I) ⊆ H ⁻¹' O := by
    rintro ⟨u,t⟩ ⟨hu,_⟩
    change u = 0 at hu
    subst u
    exact show H (0,t) ∈ O from (h0 t).symm ▸ hx
  obtain ⟨U,W,hU,_,hu,hw,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage hc) h
  filter_upwards [hU.mem_nhds (hu rfl)] with u h
  exact fun t => hO (he ⟨h,hw (mem_univ t)⟩)

end
end CFMP7.Winding.Puncture
