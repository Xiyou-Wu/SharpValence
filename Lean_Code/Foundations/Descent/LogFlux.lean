import Lean_Code.Foundations.Descent.LogSupport

/-! R2. Sharp displacement flux bound on one disk. No differentiability or
injectivity of the boundary map is needed. The inequality is strict
unless the two relative radii agree. -/
namespace CFMP7.Descent.LogDisk
open Real Set
noncomputable section

variable {r s : ℝ} {u v : ℝ → ℝ}

theorem Good.contR (h : Good r) : Continuous (R r) := by
  unfold R D
  exact continuous_const.div (by fun_prop) (fun a => (h.positive a).ne')

theorem Good.contX (h : Good r) : Continuous (X r) :=
  continuous_iff_continuousAt.mpr fun a => (h.dX a).continuousAt

theorem Good.contY (h : Good r) : Continuous (Y r) :=
  continuous_iff_continuousAt.mpr fun a => (h.dY a).continuousAt

def normal (r : ℝ) (u v : ℝ → ℝ) (a : ℝ) :=
  R r a * (cos a * u a + sin a * v a)

def flux (r : ℝ) (u v : ℝ → ℝ) :=
  ∫ a in (0:ℝ)..2*π, normal r u v a

structure Image (r s : ℝ) (u v : ℝ → ℝ) : Prop where
  src : Good r
  dst : Good s
  hor : Continuous u
  ver : Continuous v
  image : ∃ x y, ∀ a, ∃ b,
    u a = x + X s b - X r a ∧ v a = y + Y s b - Y r a

theorem Image.cont (h : Image r s u v) : Continuous (normal r u v) :=
  h.src.contR.mul ((continuous_cos.mul h.hor).add (continuous_sin.mul h.ver))

def major (r s x y a : ℝ) := area s - area r + R r a * (cos a * x + sin a * y)

theorem major_cont (h : Good r) (s x y : ℝ) : Continuous (major r s x y) :=
  continuous_const.add (h.contR.mul ((continuous_cos.mul continuous_const).add
    (continuous_sin.mul continuous_const)))

theorem major_eq (h : Good r) (s x y : ℝ) :
    (∫ a in (0:ℝ)..2*π, major r s x y a) = 2*π*(area s - area r) := by
  let f (a : ℝ) := (area s - area r) * a + x * Y r a - y * X r a
  have hd (a : ℝ) (_ : a ∈ uIcc 0 (2*π)) : HasDerivAt f (major r s x y a) a := by
    convert (((hasDerivAt_id' a).const_mul (area s - area r)).add
      ((h.dY a).const_mul x)).sub ((h.dX a).const_mul y) using 1
    unfold major
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((major_cont h s x y).intervalIntegrable _ _)]
  simp [f,X,Y,D]
  ring


theorem Image.estimate (h : Image r s u v) :
    flux r u v ≤ 2*π*(area s - area r) ∧
      (r ≠ s → flux r u v < 2*π*(area s - area r)) := by
  obtain ⟨x,y,hxy⟩ := h.image
  have bound (a : ℝ) : normal r u v a ≤ major r s x y a ∧
      (r ≠ s → normal r u v a < major r s x y a) := by
    obtain ⟨b,hb,hb'⟩ := hxy a
    have le := mul_le_mul_of_nonneg_left (projection a h.dst b) (h.src.curvature a).le
    have hh := support_strict a h.src h.dst
    unfold proj at le
    unfold support at le hh
    rw [normal,major,hb,hb']
    by_cases hn : r = s
    · subst s
      exact ⟨by linarith only [le],fun h => (h rfl).elim⟩
    have := hh hn
    exact ⟨by linarith only [this,le],fun _ => by linarith only [this,le]⟩
  have hc := major_cont h.src s x y
  rw [← major_eq h.src s x y]
  refine ⟨intervalIntegral.integral_mono_on (by positivity) (h.cont.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun a _ => (bound a).1),fun ne => ?_⟩
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) h.cont.continuousOn hc.continuousOn (fun a _ => (bound a).1)
    ⟨0,⟨le_rfl,by positivity⟩,(bound 0).2 ne⟩

/-- The area and flux identities force identical relative radii
and therefore identical cylindrical heights. -/
theorem equal_height {I : Type} {r s : I → ℝ} {u v : I → ℝ → ℝ} {L M : ℝ}
    (h : ∀ i, Image (r i) (s i) (u i) (v i))
    (hr : HasSum (fun i => area (r i)) L) (hs : HasSum (fun i => area (s i)) M)
    (hf : HasSum (fun i => flux (r i) (u i) (v i)) (2*π*(M-L))) :
    M = L := by
  have eq (i : I) : r i = s i := by
    by_contra hn
    exact (lt_irrefl _) (hasSum_lt (fun j => (h j).estimate.1)
      ((h i).estimate.2 hn) hf ((hs.sub hr).mul_left (2*π)))
  rw [funext eq] at hr
  exact hs.unique hr

end
end CFMP7.Descent.LogDisk
