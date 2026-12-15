import Lean_Code.Proofs.Sharp.Model

/-! R2 Lemma 7.2. The two sides of the Dirichlet region paired by
an element and its inverse are distinct. A nonidentity involution
would fix the hyperbolic midpoint of any two points it exchanges. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set

private theorem center_sum (z w : H) :
    ∃ (m : H) (r : ℝ), 0 < r ∧ ∀ x : H, D x z + D x w = r * D x m := by
  let a := (z.val.1 * w.val.2 + w.val.1 * z.val.2) / (z.val.2 + w.val.2)
  let c := z.val.2 * w.val.2 * (1 + ((z.val.1-w.val.1)/(z.val.2+w.val.2))^2)
  have hz := z.property
  have hw := w.property
  have hc : 0 < c := by unfold c; positivity
  let m : H := ⟨(a,√c),sqrt_pos.mpr hc⟩
  refine ⟨m, (z.val.2 + w.val.2) * √c / (z.val.2 * w.val.2),by positivity,?_⟩
  intro x
  have hx := x.property
  simp only [D,m]
  rw [sq_sqrt hc.le]
  unfold a
  field_simp
  unfold c
  field_simp
  ring

private theorem identical {x y : H} (he : D x y = D y y) : x = y := by
  have hx := x.property
  have hy := y.property
  have hh : D y y = 1 := by unfold D;field_simp;ring
  rw [hh,D] at he
  field_simp at he
  exact Subtype.ext (Prod.ext (by nlinarith [sq_nonneg (x.val.2-y.val.2)])
    (by nlinarith [sq_nonneg (x.val.1-y.val.1)]))

variable {Γ : Type} [Group Γ] [MulAction Γ H]

namespace Action
theorem inv_ne_self (h : Action Γ) {γ : Γ} (hg : γ ≠ 1) : γ⁻¹ ≠ γ := by
  intro eq
  let z : H := ⟨(0,1),one_pos⟩
  obtain ⟨m,r,hr,hm⟩ := center_sum z (γ • z)
  have gg : γ • (γ • z) = z := by
    conv_lhs => lhs;rw [← eq]
    exact inv_smul_smul γ z
  apply hg (h.free γ m (identical _))
  apply mul_left_cancel₀ hr.ne'
  rw [← hm,← hm,h.iso,add_comm]
  exact congrArg (D m z + ·) (by simpa only [gg] using h.iso γ m (γ • z))

theorem face_pair (h : Action Γ) (o : H) (γ : Γ) (x : H) :
    x ∈ face Γ o γ ↔ γ⁻¹ • x ∈ face Γ o γ⁻¹ := by
  have e (z : H) : D (γ⁻¹ • x) z = D x (γ • z) := by
    rw [← h.iso γ (γ⁻¹ • x) z,smul_inv_smul]
  constructor
  · rintro ⟨hx,he⟩
    constructor
    · intro δ
      rw [e,e,← he,← mul_smul]
      exact hx _
    · rw [e,e,smul_inv_smul,he]
  · rintro ⟨hx,he⟩
    rw [e,e,smul_inv_smul] at he
    refine ⟨fun δ => ?_,he.symm⟩
    have hu := hx (γ⁻¹ * δ)
    rw [e,e,he,mul_smul,smul_inv_smul] at hu
    exact hu

theorem face_nontrivial (h : Action Γ) (o : H) (γ : Γ) :
    (face Γ o γ).Nontrivial ↔ (face Γ o γ⁻¹).Nontrivial := by
  have one (δ : Γ) (k : (face Γ o δ).Nontrivial) : (face Γ o δ⁻¹).Nontrivial := by
    obtain ⟨x,hx,y,hy,ne⟩ := k
    exact ⟨_,(h.face_pair o δ x).mp hx,_,(h.face_pair o δ y).mp hy,
      fun e => ne (by simpa using congrArg (δ • ·) e)⟩
  exact ⟨one γ,fun k => by simpa using one γ⁻¹ k⟩

theorem jump_iff (h : Action Γ) {o z : H} (γ : Γ) (hz : z ∈ cell Γ o) :
    γ • z ∈ cell Γ o ↔ z ∈ face Γ o γ⁻¹ := by
  constructor
  · intro hm
    have le := hm γ
    rw [h.iso,← h.iso γ⁻¹ (γ • z) o,inv_smul_smul] at le
    exact ⟨hz,le_antisymm (hz _) le⟩
  intro hf
  simpa only [inv_inv] using ((h.face_pair o γ⁻¹ z).mp hf).1

theorem move_face (h : Action Γ) {o z : H} (γ : Γ) (hz : z ∈ cell Γ o)
    (hw : γ • z ∈ cell Γ o) (δ : Γ) :
    z ∈ face Γ o δ ↔ γ • z ∈ face Γ o (γ*δ) := by
  have he : D (γ • z) o = D z o := by
    rw [← h.iso γ⁻¹ (γ • z) o,inv_smul_smul]
    exact ((h.jump_iff γ hz).mp hw).2.symm
  simp only [face,mem_setOf_eq,hz,hw,true_and,he,mul_smul,h.iso]

end Action

def vertex (Γ : Type) [Group Γ] [MulAction Γ H] (o z : H) :=
  ∃ γ δ : Γ, γ ≠ 1 ∧ δ ≠ 1 ∧ γ ≠ δ ∧ z ∈ face Γ o γ ∧ z ∈ face Γ o δ

namespace Action

theorem vertex_of_move (h : Action Γ) {o z : H} (γ : Γ) (hz : z ∈ cell Γ o)
    (hw : γ • z ∈ cell Γ o) (hv : vertex Γ o z) : vertex Γ o (γ • z) := by
  obtain ⟨a,b,ha,hb,hab,fa,fb⟩ := hv
  have e := (h.move_face γ hz hw a).mp fa
  have f := (h.move_face γ hz hw b).mp fb
  have eq : γ*a ≠ γ*b := fun h' => hab (mul_left_cancel h')
  have g : γ • z ∈ face Γ o γ := by
    simpa using (h.move_face γ hz hw 1).mp (show z ∈ face Γ o 1 from ⟨hz,by rw [one_smul]⟩)
  by_cases ea : γ*a = 1
  · exact ⟨γ,γ*b,by intro h';rw [h',one_mul] at ea;exact ha ea,
      fun h' => eq (ea.trans h'.symm),fun h' => hb (mul_left_cancel (h'.symm.trans (mul_one γ).symm)),g,f⟩
  by_cases eb : γ*b = 1
  · exact ⟨γ,γ*a,by intro h';rw [h',one_mul] at eb;exact hb eb,ea,
      fun h' => ha (mul_left_cancel (h'.symm.trans (mul_one γ).symm)),g,e⟩
  exact ⟨_,_,ea,eb,eq,e,f⟩

theorem vertex_move (h : Action Γ) {o z : H} (γ : Γ) (hz : z ∈ cell Γ o)
    (hw : γ • z ∈ cell Γ o) : vertex Γ o z ↔ vertex Γ o (γ • z) := by
  exact ⟨h.vertex_of_move γ hz hw,fun hv => by
    simpa using h.vertex_of_move γ⁻¹ hw (by simpa using hz) hv⟩

theorem vertex_pair (h : Action Γ) {o z : H} {γ : Γ} (hz : z ∈ face Γ o γ) :
    vertex Γ o z ↔ vertex Γ o (γ⁻¹ • z) :=
  h.vertex_move γ⁻¹ hz.1 ((h.face_pair o γ z).mp hz).1

theorem two_moves (h : Action Γ) {o z : H} {γ : Γ} (hg : γ ≠ 1)
    (hz : z ∈ face Γ o γ) (hv : ¬vertex Γ o z) (δ : Γ) (hw : δ • z ∈ cell Γ o) :
    δ = 1 ∨ δ = γ⁻¹ := by
  by_cases e : δ = 1
  · exact .inl e
  right
  by_contra ne
  exact hv ⟨γ,δ⁻¹,hg,inv_ne_one.mpr e,
    fun eq => ne (by rw [eq,inv_inv]),hz,(h.jump_iff δ hz.1).mp hw⟩

end Action
end CFMPA.Dir
