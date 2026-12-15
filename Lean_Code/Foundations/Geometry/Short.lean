import Lean_Code.Foundations.Geometry.Rim
import Lean_Code.Foundations.Shared.Paths
import Lean_Code.Foundations.Winding.Trace

/-! R1 §4 to §5. Turn sums telescope modulo a full revolution.
    No simplicity assumption on a tagged path is needed. -/
noncomputable section
namespace CFMP7.Ball
open Real Winding Spec
open scoped ComplexConjugate

variable {V : Type} {D : Ball.Complex V} {t : Tet V} {p : V → V3} {R : Frames}

theorem turn_coe {u v : V4} (hu : rayOf u ≠ 0) (hv : rayOf v ≠ 0) :
    (turn u v : Angle) = ((rayOf v).arg : Angle) - ((rayOf u).arg : Angle) := by
  rw [turn_arg hu hv, Complex.arg_mul_coe_angle (by simpa) hv, Complex.arg_conj_coe_angle]
  abel

theorem trace_coe (n : V → V4) (x y : V) (l : List V)
    (hn : ∀ z ∈ x :: (l ++ [y]), rayOf (n z) ≠ 0) :
    (traceAngle n (x :: (l ++ [y])) : Angle) =
    ((rayOf (n y)).arg : Angle) - ((rayOf (n x)).arg : Angle) := by
  induction l generalizing x with
  | nil =>
    simpa [traceAngle] using turn_coe (hn x (by simp)) (hn y (by simp))
  | cons z zs ih =>
    have H := ih z (fun w hw => hn w (List.mem_cons_of_mem x hw))
    have step : traceAngle n (x :: (z :: zs ++ [y])) =
        turn (n x) (n z) + traceAngle n (z :: (zs ++ [y])) := by simp [traceAngle]
    rw [step, Angle.coe_add, H, turn_coe (hn x (by simp)) (hn z (by simp))]
    abel

theorem principal_short (n : V → V4) (x y : V) (l : List V)
    (hn : ∀ z ∈ x :: (l ++ [y]), rayOf (n z) ≠ 0)
    (hs : |traceAngle n (x :: (l ++ [y]))| < π-1/200) :
    |turn (n x) (n y)| < π-1/200 := by
  have he := trace_coe n x y l hn
  have hx := hn x (by simp)
  have hy := hn y (by simp)
  rw [← turn_coe hx hy,turn_arg hx hy] at he
  rw [turn_arg hx hy, ← Complex.arg_coe_angle_toReal_eq_arg,
    ← he, Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr]
  · exact hs
  · rw [abs_lt] at hs
    constructor <;> linarith

theorem aligned_ne_zero (h : Representative D p) (hc : Concentric D t p R)
    (a : Pair) (hi : Inside D t a.1) {x : V}
    (h0 : x ≠ axes t a 0) (h1 : x ≠ axes t a 1) :
    rayOf (transformed p R a x) ≠ 0 := by
  let n := transformed p R a
  let s := axes t a
  obtain ⟨_,_,iso,hc',hp,hn,he⟩ := hc a hi
  have hv (z : V) : lorentz (n z) (n z) = 1 :=
    (iso _ _).trans (normal_unit (h.1 _))
  have hl (z w : V) : -lorentz (n z) (n w) = X p z w := congrArg Neg.neg (iso _ _)
  have align : Aligned (n (s 0)) (n (s 1)) :=
    ⟨hv _, hv _, ⟨(hc' 0).1,(hc' 0).2,hc' 1⟩, ⟨hp,hn⟩, he⟩
  have eq := align.face (hv x)
  simp only [hl] at eq
  have H := Gram.face_pos (axis_lower h (axes_lower a hi)).le (X_ge h h0.symm) (X_ge h h1.symm)
  intro hz
  have hx : n x 1 = 0 := congrArg Complex.re hz
  have hy : n x 2 = 0 := congrArg Complex.im hz
  rw [eq, hx, hy] at H
  norm_num at H

variable [DecidableEq V]

theorem final_turn (h : Representative D p) (ht : t ∈ D.blocks) (hc : Concentric D t p R)
    (a : Pair) (hi : Inside D t a.1) (γ : Branch V)
    (hf : Final D t a.1 a.2 γ) (hs : |L t p R a.1 a.2 γ| < π-1/200) :
    angleAt p (axes t a) < π-1/200 := by
  let v := axes t a
  let n := transformed p R a
  have hv : Valid D v γ.1 := hf.1
  obtain ⟨j,hj⟩ := hf.2.2
  have inj := axes_inj (D.simple t ht) a
  let good := fun x => x ≠ v 0 ∧ x ≠ v 1
  have gx : good (v 2) := ⟨inj.ne (by decide), inj.ne (by decide)⟩
  have gy : good (v 3) := ⟨inj.ne (by decide), inj.ne (by decide)⟩
  have gz (z : V) (he : z ∉ Set.range v) : good z :=
    ⟨fun hh => he ⟨0,hh.symm⟩,fun hh => he ⟨1,hh.symm⟩⟩
  have gl : good (γ.1.y j) := gz _ (hv.free _ (by simp [old]))
  have keep {l l' : List V} (hr : Refines D v γ.1 l l')
      (h0 : ∀ z ∈ l, good z) : ∀ z ∈ l', good z := by
    induction hr with
    | refl => exact h0
    | @step u w _ _ z _ _ _ hz _ ih =>
      intro y hy
      by_cases he : y = z
      · exact he.symm ▸ gz z hz
      exact ih y (by simpa [he] using hy)
  have hk := keep (hv.built γ.2) (by rw [hj]; simp [route,seed,ends,gx,gy,gl])
  change |traceAngle n (route v (γ.1.tag γ.2) (γ.1.mid γ.2))| < _ at hs
  rw [hj] at hs hk
  rw [← turn_eq h hc a hi (axis_lower h (axes_lower a hi))]
  exact principal_short n (v 2) (v 3) (γ.1.mid γ.2)
    (fun z hz => aligned_ne_zero h hc a hi (hk z hz).1 (hk z hz).2) hs

theorem bound_of_short (h : Representative D p) (ht : t ∈ D.blocks)
    (hc : Concentric D t p R) (hu : ∀ x y, inner D x y → X p x y ≤ 32)
    (hs : ∀ a : Pair, Inside D t a.1 →
      ∃ γ, Final D t a.1 a.2 γ ∧ |L t p R a.1 a.2 γ| < π-1/200) :
    1/3000 < A p t ^ 2 := by
  apply bound_of_angle h ht hu
  intro a hi
  obtain ⟨γ,hf,hs'⟩ := hs a hi
  exact (final_turn h ht hc a hi γ hf hs').le

end CFMP7.Ball
