import Lean_Code.Proofs.Global.OrientedSides

/-! R2 Lemma 7.2. Move each lifted vertex into a fixed representative
of its fiber. Freeness implies the same transport on both ends of a
matched ray, including loops and repeated vertices. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set Filter Topology
open scoped Classical

variable {Y F : Type} [TopologicalSpace Y] {p : Plane → Y}
    {t : F → Triangle} {next : Equiv.Perm (Dart F)} {η : F → ℝ}

theorem tangent_atlas (hp : IsCoveringMap (fun x : H => p x.val))
    (act : Action (Deck p)) (direct : ∀ γ : Deck p, ∀ z : H, 0 < (frame γ z).det)
    (hcorner : ∀ j : Dart F, ∃ γ : Deck p,
      γ • (t j.1).vertex j.2 = (t (next j).1).vertex (next j).2 ∧
      ∃ x : H, ∃ s r : ℝ, 0 < s ∧ 0 < r ∧
        outward t η j = s • radial ((t j.1).vertex j.2) x ∧
        inward t η (next j) = r • radial ((t (next j).1).vertex (next j).2) (γ • x)) :
    Nonempty (TangentAtlas t next η) := by
  letI : Nonempty H := ⟨⟨(0,1),zero_lt_one⟩⟩
  let q := fun z : H => p z.val
  let b := Function.invFun q
  have hh (z : H) : q (b (q z)) = q z := Function.invFun_eq ⟨z,rfl⟩
  choose d hd using fun z : H => (deck_group p hp z (b (q z))).mp (hh z).symm
  have move (γ : Deck p) (z : H) : d (γ • z) * γ = d z := by
    have e : (d (γ • z) * γ) • z = d z • z := by
      rw [mul_smul,hd,hd,show q (γ • z) = q z from deck_proj _ _ _]
    exact (inv_mul_eq_one.mp (act.free ((d z)⁻¹*(d (γ • z)*γ)) z
      (by rw [mul_smul,e,inv_smul_smul]))).symm
  let M := fun z : H => (frame (d z) z).toContinuousLinearMap
  let v := fun j : Dart F => (t j.1).vertex j.2
  refine ⟨⟨fun j => M (v j),?_,fun j => direct _ _,?_⟩⟩
  · intro j
    refine ⟨(0,1),(0,1),zero_lt_one,zero_lt_one,fun x y => ?_⟩
    simpa only [metricAt,one_pow,div_one,dot] using frame_dot act (d (v j)) (v j) x y
  intro j
  obtain ⟨γ,hγ,x,s,r,hs,hr,ho,hi⟩ := hcorner j
  have hm (z u) : M z (radial z u) = radial (d z • z) (d z • u) := frame_radial act _ _ _
  refine ⟨s/r,div_pos hs hr,?_⟩
  change M (v j) _ = _ • M (v (next j)) _
  change γ • v j = v (next j) at hγ
  change _ = _ • radial (v j) _ at ho
  change _ = _ • radial (v (next j)) _ at hi
  rw [ho,hi,map_smul,map_smul,hm,hm,← hγ,← mul_smul,← mul_smul,move,smul_smul,
    div_mul_cancel₀ _ hr.ne',move]

end CFMPA.Sharp
