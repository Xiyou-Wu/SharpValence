import Lean_Code.Foundations.Winding.SectorCone
import Lean_Code.Foundations.Winding.Support

/-! A signed crossing counts where a principal angular interval meets
a fixed line through the origin. It changes by a coboundary when the
line changes. A route shorter than π gives the same count as its chord. -/
namespace CFMP7.Winding.Cut
open Ball Spec Real
open scoped Classical
noncomputable section

def side (z : ℂ) (u : V4) := (z / rayOf u).re
def chosen (z : ℂ) (u : V4) := if 0 < side z u then z else -z
def off (z : ℂ) (u : V4) := offset u (chosen z u)
def index (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
def count (z : ℂ) (u v : V4) :=
  if side z u * side z v < 0 then index (clockwiseArea (rayOf u) (rayOf v)) else 0

variable {z : ℂ} {u v : V4}

theorem index_neg (x : ℝ) : index (-x) = -index x := by
  unfold index
  split_ifs <;> linarith

theorem index_mul {a : ℝ} (ha : 0 < a) (x : ℝ) : index (a*x) = index x := by
  have hn : a*x < 0 ↔ x < 0 := by
    constructor
    · intro h; exact neg_of_mul_neg_right h ha.le
    · exact mul_neg_of_pos_of_neg ha
  simp [index,mul_pos_iff_of_pos_left ha,hn]

theorem off_pos (h : side z u ≠ 0) : 0 < (chosen z u / rayOf u).re := by
  unfold chosen
  split
  · assumption
  · rw [neg_div,Complex.neg_re]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) h)

theorem off_mem (h : side z u ≠ 0) : |off z u| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (off_pos h))

theorem ray_ne (h : side z u ≠ 0) : rayOf u ≠ 0 := by
  intro he
  simp [side,he] at h

theorem cut_ne (h : side z u ≠ 0) : z ≠ 0 := by
  intro he
  simp [side,he] at h

theorem angle_off (h : side z u ≠ 0) :
    (off z u : Angle) = (z.arg : Angle) + (if 0 < side z u then 0 else (π : Angle))
      - ((rayOf u).arg : Angle) := by
  have hn : chosen z u ≠ 0 := by unfold chosen; split <;> simp [cut_ne h]
  rw [off,offset,Complex.arg_div_coe_angle hn (ray_ne h)]
  unfold chosen
  split
  · simp
  · rw [Complex.arg_neg_coe_angle (cut_ne h)]

theorem off_flip {a b : ℝ} (ha : |a| < π) (hb : |b| < π)
    (he : (a : Angle) = (b : Angle) + (π : Angle)) :
    (a < 0 ∧ a = b - π) ∨ (0 < a ∧ a = b + π) := by
  rw [← Angle.coe_add] at he
  obtain ⟨k,hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp he
  rw [abs_lt] at ha hb
  have hl : -1 ≤ k := by
    by_contra! h
    have hh : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    linarith [mul_le_mul_of_nonneg_left hh pi_pos.le]
  have hu : k ≤ 0 := by
    by_contra! h
    have hh : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left hh pi_pos.le]
  rcases (show k = -1 ∨ k = 0 by omega) with rfl|rfl
  · norm_num at hk
    left; constructor <;> linarith
  · norm_num at hk
    right; constructor <;> linarith

theorem turn_cut (hu : side z u ≠ 0) (hv : side z v ≠ 0)
    (ht : |turn u v| < π) :
    turn u v = off z u - off z v - π * count z u v := by
  have he := Ball.turn_coe (ray_ne hu) (ray_ne hv)
  have heq : (turn u v : Angle) = ((off z u - off z v : ℝ) : Angle) +
      (if side z u * side z v < 0 then (π : Angle) else 0) := by
    rw [he,Angle.coe_sub,angle_off hu,angle_off hv]
    rcases lt_or_gt_of_ne hu with h|h <;> rcases lt_or_gt_of_ne hv with h'|h'
    · simp only [if_neg h.not_gt,if_neg h'.not_gt,
        if_neg (mul_pos_of_neg_of_neg h h').not_gt]
      abel
    · simp only [if_neg h.not_gt,if_pos h',if_pos (mul_neg_of_neg_of_pos h h')]
      conv_rhs => rhs; rw [← Angle.neg_coe_pi]
      abel
    · simp only [if_pos h,if_neg h'.not_gt,if_pos (mul_neg_of_pos_of_neg h h')]
      abel
    · simp only [if_pos h,if_pos h',if_neg (mul_pos h h').not_gt]
      abel
  have hb : |off z u - off z v| < π := by
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp (off_mem hu),abs_lt.mp (off_mem hv)]
  unfold count
  by_cases hh : side z u * side z v < 0
  · rw [if_pos hh] at heq ⊢
    have hc : clockwiseArea (rayOf u) (rayOf v) =
        ‖rayOf u‖ * ‖rayOf v‖ * Real.sin (-turn u v) := by
      rw [clockwiseArea_eq (ray_ne hu) (ray_ne hv),← Angle.sin_coe,Angle.coe_neg,he,
        neg_sub]
    rw [hc,index_mul (mul_pos (norm_pos_iff.mpr (ray_ne hu)) (norm_pos_iff.mpr (ray_ne hv)))]
    rcases off_flip ht hb heq with ⟨hl,he'⟩|⟨hl,he'⟩
    · have hsin := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hl)
        (neg_lt.mp (abs_lt.mp ht).1)
      rw [index,if_pos hsin,he']; ring
    · have hsin := Real.sin_neg_of_neg_of_neg_pi_lt (neg_neg_of_pos hl)
        (neg_lt_neg (abs_lt.mp ht).2)
      rw [index,if_neg hsin.not_gt,if_pos hsin,he']; ring
  · rw [if_neg hh,add_zero] at heq
    rw [if_neg hh,mul_zero,sub_zero]
    exact (Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp ht).1,(abs_lt.mp ht).2.le⟩).symm.trans
      ((congrArg Angle.toReal heq).trans
        (Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hb).1,(abs_lt.mp hb).2.le⟩))

theorem short_rim {r : ℂ} (hn : r ≠ 0) (h1 : 0 < (r / rayOf u).re)
    (h2 : 0 < (r / rayOf v).re) : |turn u v| < π := by
  rw [short_turn hn h1 h2,abs_lt]
  unfold offset
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1))
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2))
  constructor <;> linarith

variable {V : Type} {D : Ball.Complex V} {t : Tet V} {n : V → V4}

theorem walk_eq (hp : HalfPlanes D t n) (x y : V) (l : List V)
    (hf : (x :: (l ++ [y])).IsChain (rim D))
    (ha : ∀ a ∈ x :: (l ++ [y]), away t a)
    (hn : ∀ a, away t a → side z (n a) ≠ 0) :
    traceAngle n (x :: (l ++ [y])) = off z (n x) - off z (n y) -
      π * walk (fun a b => count z (n a) (n b)) (x :: (l ++ [y])) := by
  have step (a b) (h : rim D a b) (ha : away t a) (hb : away t b) :=
    turn_cut (hn a ha) (hn b hb) (by
      obtain ⟨_,hr,hu,hv⟩ := hp.1 a b ha hb h
      exact short_rim hr hu hv)
  induction l generalizing x with
  | nil =>
    have h := step x y (List.isChain_cons_cons.mp hf).1 (ha x (by simp)) (ha y (by simp))
    simpa [traceAngle,walk] using h
  | cons a l ih =>
    rw [List.cons_append,List.isChain_cons_cons] at hf
    have h := step x a hf.1 (ha x (by simp)) (ha a (by simp))
    have he := ih a hf.2 (fun w hw => ha w (List.mem_cons_of_mem _ hw))
    change walk (fun a b => turn (n a) (n b)) (x :: a :: (l ++ [y])) = _
    rw [List.cons_append,walk_cons,walk_cons (fun a b => count z (n a) (n b)),h]
    change _ + traceAngle n (a :: (l ++ [y])) = _
    rw [he]; ring

theorem walk_short (hp : HalfPlanes D t n) (x y : V) (l : List V)
    (hf : (x :: (l ++ [y])).IsChain (rim D))
    (ha : ∀ a ∈ x :: (l ++ [y]), away t a)
    (hn : ∀ a, away t a → side z (n a) ≠ 0)
    (hs : |traceAngle n (x :: (l ++ [y]))| < π-1/200) :
    walk (fun a b => count z (n a) (n b)) (x :: (l ++ [y])) = count z (n x) (n y) := by
  have hr := fun a h => ray_ne (hn a (ha a h))
  have hu := hn x (ha x (by simp))
  have hv := hn y (ha y (by simp))
  have hθ : |turn (n x) (n y)| < π :=
    (principal_short n x y l hr hs).trans (by linarith)
  have he := trace_coe n x y l hr
  rw [← Ball.turn_coe (ray_ne hu) (ray_ne hv)] at he
  have he' := congrArg Angle.toReal he
  have ht := abs_lt.mp (hs.trans (show π-1/200 < π by linarith))
  rw [Angle.toReal_coe_eq_self_iff.mpr ⟨ht.1,ht.2.le⟩,
    Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hθ).1,(abs_lt.mp hθ).2.le⟩,
    walk_eq hp _ _ _ hf ha hn,turn_cut hu hv hθ] at he'
  apply mul_left_cancel₀ pi_pos.ne'
  linarith only [he']

theorem count_skew (z : ℂ) (u v : V4) : count z u v = -count z v u := by
  have he : clockwiseArea (rayOf v) (rayOf u) = -clockwiseArea (rayOf u) (rayOf v) := by
    unfold clockwiseArea; ring
  unfold count
  rw [mul_comm (side z v),he,index_neg]
  split <;> simp

theorem count_closed (hp : HalfPlanes D t n) (hn : ∀ a, away t a → side z (n a) ≠ 0)
    {a b c : V} (ha : away t a) (hb : away t b) (hc : away t c) (hf : outer D a b c) :
    count z (n a) (n b) = count z (n a) (n c) + count z (n c) (n b) := by
  obtain ⟨r,hr,h1,h2,h3⟩ := hp.2 a b c ha hb hc hf
  have h := turn_cut (hn _ ha) (hn _ hb) (short_rim hr h1 h2)
  have h' := turn_cut (hn _ ha) (hn _ hc) (short_rim hr h1 h3)
  have h'' := turn_cut (hn _ hc) (hn _ hb) (short_rim hr h3 h2)
  rw [short_turn hr h1 h2] at h
  rw [short_turn hr h1 h3] at h'
  rw [short_turn hr h3 h2] at h''
  apply mul_left_cancel₀ pi_pos.ne'
  linarith only [h,h',h'']

end
end CFMP7.Winding.Cut

