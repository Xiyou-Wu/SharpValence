import Lean_Code.Foundations.Descent.IdealCover

/-! No change of basepoint is necessary. A point far along an
ideal chord has small pairing with its endpoint in light-cone coordinates. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

def light (u : Space) : V4 := ![1,u 0,u 1,u 2]

theorem light_null {u : Space} (hu : ∑ i, u i ^ 2 = 1) : lorentz (light u) (light u) = 0 := by
  rw [Fin.sum_univ_three] at hu
  change -(1*1) + u 0*u 0 + u 1*u 1 + u 2*u 2 = (0:ℝ)
  nlinarith

private def dot (u v : Space) := ∑ i, u i * v i

private theorem klein_sq (x : H) :
    dot (klein x) (klein x) = 1 - 1 / (x.val 0)^2 := by
  have h := x.property.1
  have hp := x.property.2
  unfold lorentz at h
  simp only [dot,klein,Fin.sum_univ_three]
  change x.val 1 / x.val 0 * (x.val 1 / x.val 0) +
    x.val 2 / x.val 0 * (x.val 2 / x.val 0) +
    x.val 3 / x.val 0 * (x.val 3 / x.val 0) = _
  field_simp
  linarith

private theorem chord_open {K : Set H} (hk : Convex ℝ (klein '' K))
    {u : Space} (hu : u ∈ ideal K) {T : ℝ} (ht : 0 < T) :
    ∃ z ∈ klein '' K, 1 - 1 / T^2 < dot z z ∧ dot z z < dot u z := by
  obtain ⟨_,_,⟨a,hKa,rfl⟩⟩ := mem_closure_iff.mp hu.1 Set.univ isOpen_univ (Set.mem_univ _)
  have ha : dot (klein a) (klein a) < 1 := by rw [klein_sq]; exact sub_lt_self _ (by have := a.property.2; positivity)
  have h1 : dot u u = 1 := by simpa [dot,pow_two] using hu.2
  have hab : -1 ≤ dot u (klein a) ∧ dot u (klein a) < 1 := by
    have hl := Finset.sum_nonneg (s := Finset.univ) (fun i => fun _ => sq_nonneg (u i + klein a i))
    have hr := Finset.sum_nonneg (s := Finset.univ) (fun i => fun _ => sq_nonneg (u i - klein a i))
    simp only [dot, Fin.sum_univ_three] at *
    constructor <;> nlinarith
  let t := 1 / (8*(T^2+1))
  have pos : 0 < t := by unfold t; positivity
  have sm : t < 1 / 2 := by
    unfold t
    rw [div_lt_iff₀ (by positivity : 0 < (8:ℝ)*(T^2+1))]
    nlinarith
  have lt : 4*t < 1/T^2 := by
    unfold t
    field_simp
    nlinarith
  let z := t • klein a + (1-t) • u
  have hz : z ∈ closure (klein '' K) :=
    hk.closure (subset_closure ⟨a,hKa,rfl⟩) hu.1 pos.le (by linarith) (by ring)
  have hq : dot z z = t^2 * dot (klein a) (klein a) + (1-t)^2 * 1 +
      2*t*(1-t)*dot u (klein a) := by
    have h1' := h1
    simp only [z,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three] at h1' ⊢
    nlinarith [congrArg (fun r : ℝ => (1-t)^2*r) h1', congrArg (fun r : ℝ => (1-t)*r) h1']
  have hd : dot u z = t*dot u (klein a) + (1-t)*1 := by
    have h1' := h1
    simp only [z,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three] at h1' ⊢
    nlinarith [congrArg (fun r : ℝ => (1-t)^2*r) h1', congrArg (fun r : ℝ => (1-t)*r) h1']
  let U := {x : Space | 1 - 1/T^2 < dot x x ∧ dot x x < dot u x}
  have op : IsOpen U := by
    have h : Continuous (fun x : Space => dot x x) := by unfold dot; fun_prop
    have h' : Continuous (fun x : Space => dot u x) := by unfold dot; fun_prop
    exact (isOpen_lt continuous_const h).inter (isOpen_lt h h')
  have hz' : z ∈ U := by
    rw [Set.mem_setOf_eq,hq,hd]
    constructor
    · have hpos : 0 ≤ dot (klein a) (klein a) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      nlinarith [mul_nonneg (sq_nonneg t) hpos,
        mul_nonneg (mul_nonneg pos.le (by linarith : 0 ≤ 1-t)) (by linarith : 0 ≤ dot u (klein a)+1)]
    · nlinarith [mul_pos (sq_pos_of_pos pos) (sub_pos.mpr ha),
        mul_pos (mul_pos pos (by linarith : 0 < 1-2*t)) (sub_pos.mpr hab.2)]
  obtain ⟨w,hw,hi⟩ := mem_closure_iff.mp hz U op hz'
  exact ⟨w,hi,hw⟩

theorem ideal_ray {K : Set H} (hk : Convex ℝ (klein '' K))
    {u : Space} (hu : u ∈ ideal K) {T : ℝ} (ht : 0 < T) :
    ∃ x ∈ K, T < x.val 0 ∧ 0 < -lorentz (light u) x.val ∧
      (-lorentz (light u) x.val) * x.val 0 ≤ 1 := by
  obtain ⟨_,⟨x,hx,rfl⟩,hl,hr⟩ := chord_open hk hu ht
  have hp := x.property.2
  rw [klein_sq] at hl hr
  have hT : T < x.val 0 := by
    field_simp at hl
    nlinarith
  have h1 : dot u u = 1 := by simpa [dot,pow_two] using hu.2
  have h2 : dot (klein x) (klein x) < 1 := by rw [klein_sq]; exact sub_lt_self _ (by positivity)
  have h3 : dot u (klein x) < 1 := by
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun i => fun _ => sq_nonneg (u i - klein x i))
    simp only [dot, Fin.sum_univ_three] at h1 h2 hh ⊢
    nlinarith
  have eq : -lorentz (light u) x.val = (1 - dot u (klein x))*x.val 0 := by
    simp only [dot,klein,Fin.sum_univ_three]
    change -( -(1*x.val 0) + u 0*x.val 1 + u 1*x.val 2 + u 2*x.val 3) =
      (1-(u 0*(x.val 1/x.val 0) + u 1*(x.val 2/x.val 0) + u 2*(x.val 3/x.val 0)))*x.val 0
    field_simp
    ring
  refine ⟨x,hx,hT,by rw [eq]; exact mul_pos (sub_pos.mpr h3) hp,?_⟩
  rw [eq]
  field_simp at hr
  nlinarith

end
end CFMP7.Descent.Rigidity
