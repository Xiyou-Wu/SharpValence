import Lean_Code.Proofs.Sharp.Parabolic

/-! Tangent coordinates on the upper half plane. The hyperbolic cosine
determines their scalar products, even under orientation-reversing actions. -/
noncomputable section
namespace CFMPA.Dir.Sector
open CFMPA.HalfPlane Real Set Filter Topology

def radial (z w : H) : XY :=
  ((w.val.1-z.val.1)/w.val.2,
    ((w.val.1-z.val.1)^2+w.val.2^2-z.val.2^2)/(2*z.val.2*w.val.2))

def dot (u v : XY) : ℝ := u.1*v.1+u.2*v.2

theorem radial_dot (z u v : H) :
    dot (radial z u) (radial z v) = D z u * D z v - D u v := by
  have hu := u.property
  have hv := v.property
  have hz := z.property
  unfold dot radial D
  dsimp
  field_simp
  ring

theorem radial_cont (z : H) : Continuous (radial z) := by
  have hz := z.property
  unfold radial
  refine Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop)
    (fun w => w.property.ne')) (Continuous.div (by fun_prop) (by fun_prop) ?_)
  intro w
  have := w.property
  positivity

theorem radial_self (z : H) : radial z z = 0 := by
  ext <;> simp [radial]

def hor (z : H) : H :=
  ⟨(z.val.1+3*z.val.2/5,4*z.val.2/5),by have := z.property; dsimp; positivity⟩
def ver (z : H) : H :=
  ⟨(z.val.1,2*z.val.2),by have := z.property; dsimp; positivity⟩

theorem hor_eq (z : H) : radial z (hor z) = (3/4,0) := by
  have := z.property
  ext <;> simp only [radial,hor] <;> field_simp <;> ring

theorem ver_eq (z : H) : radial z (ver z) = (0,3/4) := by
  have := z.property
  ext <;> simp only [radial,ver] <;> field_simp <;> ring

def rot (u v : XY) : XY →ₗ[ℝ] XY where
  toFun x := (4*x.1/3) • u + (4*x.2/3) • v
  map_add' x y := by ext <;> simp <;> ring
  map_smul' k x := by ext <;> simp <;> ring

theorem rot_dot {u v : XY} (a : dot u u = 9/16)
    (b : dot v v = 9/16) (c : dot u v = 0) (x y : XY) :
    dot (rot u v x) (rot u v y) = dot x y := by
  simp [dot,rot] at *
  linear_combination 16*x.1*y.1/9*a + 16*x.2*y.2/9*b +
    (16*x.1*y.2/9+16*x.2*y.1/9)*c

variable {Γ : Type} [Group Γ] [MulAction Γ H] (act : Action Γ)

def frame (γ : Γ) (z : H) :=
  rot (radial (γ • z) (γ • hor z)) (radial (γ • z) (γ • ver z))

include act
theorem moved (γ : Γ) (z w u : H) :
    dot (radial (γ • z) (γ • w)) (radial (γ • z) (γ • u)) =
      dot (radial z w) (radial z u) := by
  rw [radial_dot,radial_dot,act.iso,act.iso,act.iso]

theorem frame_dot (γ : Γ) (z : H) (x y : XY) :
    dot (frame γ z x) (frame γ z y) = dot x y := by
  apply rot_dot <;> rw [moved act] <;> norm_num [hor_eq,ver_eq,dot]

theorem frame_inj (γ : Γ) (z : H) : Function.Injective (frame γ z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := frame_dot act γ z x x
  rw [hx] at h
  simp [dot] at h
  ext <;> simp <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2]

theorem frame_radial (γ : Γ) (z w : H) :
    frame γ z (radial z w) = radial (γ • z) (γ • w) := by
  have e : dot (frame γ z (radial z w)) (radial (γ • z) (γ • w)) =
      dot (radial z w) (radial z w) := by
    have a := moved act γ z (hor z) w
    have b := moved act γ z (ver z) w
    rw [hor_eq] at a
    rw [ver_eq] at b
    simp [frame,rot,dot] at *
    linear_combination 4*(radial z w).1/3*a+4*(radial z w).2/3*b
  have eq {a b : XY} (h : dot a a = dot b b) (h' : dot a b = dot b b) : a = b := by
    unfold dot at *
    ext <;> nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  exact eq ((frame_dot act γ z _ _).trans (moved act γ z w w).symm)
    (e.trans (moved act γ z w w).symm)

theorem action_cont (γ : Γ) : Continuous (fun z : H => γ • z) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hs : Continuous (fun w : H => radial (γ • z) (γ • w)) := by
    simp_rw [← frame_radial act]
    exact (frame γ z).continuous_of_finiteDimensional.comp (radial_cont z)
  have hc : Continuous (fun w : H => D z w) := by
    have := z.property
    unfold D
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro w
    have := w.property
    positivity
  have h : ContinuousAt (fun w : H => (γ • w).val.2) z := by
    have e : (fun w : H => (γ • w).val.2) =
        (fun w : H => (γ • z).val.2 / (D z w - (radial (γ • z) (γ • w)).2)) := by
      ext w
      rw [← act.iso γ z w]
      have := (γ • z).property
      have := (γ • w).property
      have E : D (γ • z) (γ • w) - (radial (γ • z) (γ • w)).2 =
          (γ • z).val.2 / (γ • w).val.2 := by
        simp only [D,radial]
        field_simp
        ring
      rw [E]
      field_simp
    rw [e]
    apply continuousAt_const.div (hc.continuousAt.sub hs.snd.continuousAt)
    simp [D_self,radial_self]
  apply tendsto_subtype_rng.mpr
  change ContinuousAt (fun w : H => ((γ • w).val.1,(γ • w).val.2)) z
  refine ContinuousAt.prodMk ?_ h
  have e : (fun w : H => (γ • w).val.1) =
      fun w : H => (γ • z).val.1 + (radial (γ • z) (γ • w)).1 * (γ • w).val.2 := by
    ext w
    simp [radial,div_mul_cancel₀ _ (γ • w).property.ne']
  rw [e]
  exact continuousAt_const.add (hs.fst.continuousAt.mul h)
end CFMPA.Dir.Sector
