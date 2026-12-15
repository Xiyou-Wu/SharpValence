import Lean_Code.Proofs.Hessian.Uniform

/-! R2 §10. The signed inverse in angle coordinates extends analytically
across the entire closed angle cube. The logarithm is the real inverse
hyperbolic sine written without an extra library dependency. -/
noncomputable section
namespace CFMPA.Hessian.Closed
open CFMPA.Global CFMPA.Volume CFMP7 Set Filter Topology Real
open scoped ContDiff

def box : Set Six := {β | ∀ i, β i ∈ range7}
def inner : Set Six := {β | ∀ i, β i ∈ Ioo 0 (2*π/7)}

theorem inside {β : Six} (h : β ∈ inner) : Pos7 β := fun i => ⟨(h i).1,(h i).2.le⟩
theorem pos_sub {β : Six} (h : Pos7 β) : β ∈ box := fun i => ⟨(h i).1.le,(h i).2⟩
theorem open_inner : IsOpen inner := by
  simp only [inner,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
theorem dense_inner {β : Six} (h : β ∈ box) : (𝓝[inner] β).NeBot := by
  have he : inner = Set.univ.pi (fun _ : Fin 6 => Ioo (0:ℝ) (2*π/7)) := by ext; simp [inner,Set.pi]
  rw [← mem_closure_iff_nhdsWithin_neBot,he,closure_pi_set]
  intro i _
  rw [closure_Ioo (by positivity : (0:ℝ) ≠ 2*π/7)]
  exact h i

private def c (β : Six) (i j : Fin 6) := cos (β (Slot.perm (Flags.pick i) j))

private def Δ (β : Six) (i : Fin 6) :=
  detC (c β i 0) (c β i 1) (c β i 2) (c β i 3) (c β i 4) (c β i 5)

private def B (β : Six) (i : Fin 6) :=
  Gram.face (c β i 0) (c β i 1) (c β i 2) * Gram.face (c β i 0) (c β i 3) (c β i 4)

private def h (β : Six) (i : Fin 6) := sin (β i) * √(Δ β i) / √(B β i)
def length (β : Six) (i : Fin 6) := log (√(1+(h β i)^2) + h β i)

private theorem c_bounds {β : Six} (hb : β ∈ box) (i j : Fin 6) :
    cos (2*π/7) ≤ c β i j ∧ c β i j ≤ 1 :=
  ⟨cos_le_cos_of_nonneg_of_le_pi (hb _).1 (by linarith [pi_pos]) (hb _).2,cos_le_one _⟩

theorem det_lower {β : Six} (hb : β ∈ box) (i : Fin 6) :
    let b := cos (2*π/7)
    0 < (1+b)^3*(3*b-1) ∧ (1+b)^3*(3*b-1) ≤ Δ β i :=
  detC_floor cos7.le (c_bounds hb i 0).1 (c_bounds hb i 1).1 (c_bounds hb i 2).1
    (c_bounds hb i 3).1 (c_bounds hb i 4).1 (c_bounds hb i 5).1
    (c_bounds hb i 0).2 (c_bounds hb i 1).2 (c_bounds hb i 2).2

theorem minor_lower {β : Six} (hb : β ∈ box) (i j k : Fin 6) :
    let b := cos (2*π/7)
    0 < (1+b)^2*(2*b-1) ∧
    (1+b)^2*(2*b-1) ≤ Gram.face (cos (β i)) (cos (β j)) (cos (β k)) := by
  let b := cos (2*π/7)
  have he (i) : b ≤ cos (β i) :=
    cos_le_cos_of_nonneg_of_le_pi (hb i).1 (by linarith [pi_pos]) (hb i).2
  have ha : 28/45 < b := cos7
  have hp : 0 < b := by linarith
  have hh : 0 < 2*b-1 := by linarith
  have hm := mul_le_mul (mul_le_mul (he i) (he j) hp.le (hp.le.trans (he i))) (he k)
    hp.le (mul_nonneg (hp.le.trans (he i)) (hp.le.trans (he j)))
  refine ⟨show 0 < (1+b)^2*(2*b-1) by positivity,?_⟩
  change (1+b)^2*(2*b-1) ≤ _
  unfold Gram.face
  linarith [pow_le_pow_left₀ hp.le (he i) 2,pow_le_pow_left₀ hp.le (he j) 2,
    pow_le_pow_left₀ hp.le (he k) 2]

private theorem face_pos {β : Six} (hb : β ∈ box) (i j k l) :
    0 < Gram.face (c β i j) (c β i k) (c β i l) := by
  unfold c
  exact lt_of_lt_of_le (minor_lower hb j k l).1 (minor_lower hb _ _ _).2

theorem length_analytic {β : Six} (hb : β ∈ box) : AnalyticAt ℝ length β := by
  apply ContDiffAt.analyticAt
  refine contDiffAt_pi.mpr fun i => ?_
  have hd := (det_lower hb i).1.trans_le (det_lower hb i).2
  have he : 0 < B β i := mul_pos (face_pos hb _ _ _ _) (face_pos hb _ _ _ _)
  have ha : ContDiffAt ℝ ω (fun x => Δ x i) β := by unfold Δ c detC Gram.delta; fun_prop
  have hf : ContDiffAt ℝ ω (fun x => B x i) β := by unfold B c Gram.face; fun_prop
  have hh : ContDiffAt ℝ ω (fun x => h x i) β :=
    ((show ContDiffAt ℝ ω (fun x : Six => sin (x i)) β by fun_prop).mul (ha.sqrt hd.ne')).div
      (hf.sqrt he.ne') (sqrt_pos.mpr he).ne'
  have hu : 0 < √(1+h β i ^ 2) + h β i := by
    have hu := Real.sqrt_nonneg (1+h β i ^ 2)
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+h β i ^ 2)]
  exact (((contDiffAt_const.add (hh.pow 2)).sqrt (by positivity : 1+h β i^2 ≠ 0)).add hh).log hu.ne'

theorem length_pos {β : Six} (hp : Pos7 β) : length β = invLength β := by
  have hb := pos_sub hp
  have hc := cube_of_pos7 hp
  have hx : invLength β ∈ domain := by
    refine ⟨invLength_pos hc,?_⟩
    rw [invLength_right hc]
    exact fun i => ⟨(hp i).1,(hp i).2.trans_lt (by linarith [pi_pos])⟩
  ext i
  have hi := recover_block (invLength β) hx.1 hx.2 i
  rw [invLength_right hc] at hi
  have he : h β i = sinh (invLength β i) := by
    have hs : 0 < sin (β i) := sin_pos_of_pos_of_lt_pi (hp i).1 ((hp i).2.trans_lt (by linarith [pi_pos]))
    have ha := (det_lower hb i).1.trans_le (det_lower hb i).2
    have h₀ : 0 < 1 - c β i 0 ^ 2 := by rw [c,base_zero,← sin_sq]; positivity
    rw [invLength,sinh_arcosh (by rw [hi]; exact ch_ge _),dual_recover hc i]
    change h β i = √((dual (c β i 0) (c β i 1) (c β i 2) (c β i 3) (c β i 4) (c β i 5))^2 - 1)
    rw [dual_sinh h₀ (face_pos hb _ _ _ _) (face_pos hb _ _ _ _) ha]
    rw [show √(1 - c β i 0 ^ 2) = sin (β i) by rw [c,base_zero,← sin_sq,Real.sqrt_sq hs.le]]
    rfl
  rw [length,he,sinh_sq,add_sub_cancel,Real.sqrt_sq (cosh_pos _).le,cosh_add_sinh,log_exp]

end CFMPA.Hessian.Closed
