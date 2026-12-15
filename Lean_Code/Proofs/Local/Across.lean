import Lean_Code.Proofs.Local.Tilts
import Lean_Code.Foundations.Descent.TileCover
import Lean_Code.Foundations.Descent.Feet

/-! R2 §12. Strict bending in arbitrary developed coordinates. The
difference of the two supporting functionals vanishes on the common face.
It is nonzero, and its sign is determined by the two interior poles. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity

variable {I J : Type} {n : I → V4}

def height (p : V4) : V4 →ₗ[ℝ] ℝ where
  toFun z := -lorentz z p
  map_add' x y := by rw [lorentz_add]; ring
  map_smul' a x := by rw [lorentz_scale, RingHom.id_apply, smul_eq_mul]; ring

theorem height_def (p z : V4) : height p z = -lorentz z p := rfl

structure Pole (t : Tile n) (h : Ordinary t.A) (p : V4) : Prop where
  interior : ∀ i, 0 < t.coord h p i
  support : ∀ i, height p (n (t.label i)) = 1
  timelike : lorentz p p < 0

theorem exists_pole {t : Tile n} (h : Ordinary t.A) (hp : Tilt.Positive t.A) :
    ∃ p, Pole t h p := by
  obtain ⟨v,hv,he⟩ := hp
  refine ⟨t.F v,⟨?_,?_,?_⟩⟩
  · intro i
    change 0 < (t.basis h).symm (t.basis h v) i
    rw [LinearEquiv.symm_apply_apply]; exact hv i
  · intro i
    rw [height_def,t.cut,he,neg_neg]
  · rw [t.gram,form]
    exact Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hv i) (by rw [he]; norm_num))
      Finset.univ_nonempty

variable {a b : Tile n} {h : Ordinary a.A} {g : Ordinary b.A}
  {p q : V4} {i : Idx} {σ : Equiv.Perm Idx}

theorem Pole.height_eq (hp : Pole a h p) (x : V4) :
    height p x = ∑ j, a.coord h x j := by
  conv_lhs => rw [a.coord_expansion h x,map_sum]
  simp only [map_smul,hp.support,smul_eq_mul,mul_one]

theorem diff_height (hp : Pole a h p) (hq : Pole b g q)
    (shared : ∀ l, l ≠ i → b.label (σ l) = a.label l) (x : V4) :
    height q x - height p x = a.coord h x i * (height q (n (a.label i)) - 1) := by
  conv_lhs => rw [a.coord_expansion h x,map_sum,map_sum,← Finset.sum_sub_distrib]
  simp only [map_smul,smul_eq_mul,hp.support,← mul_sub]
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [← shared _ hj,hq.support,sub_self,mul_zero]
  · simp

theorem height_drop (hp : Pole a h p) (hq : Pole b g q)
    (shared : ∀ l, l ≠ i → b.label (σ l) = a.label l)
    (side : a.coord h (n (b.label (σ i))) i < 0)
    (x : H) (hx : a.coord h x.val i = 0)
    {v : V4} (hv : a.coord h v i < 0) : height q v < height p v := by
  have neg : a.coord h q i < 0 := by
    rw [coord_across h g shared,if_pos rfl,zero_add]
    exact mul_neg_of_pos_of_neg (hq.interior _) side
  have pos : 0 < a.coord h (p-q) i := by
    rw [map_sub,Pi.sub_apply]
    exact sub_pos.mpr (neg.trans (hp.interior _))
  have ne : p-q ≠ 0 := by
    intro e
    simp [e] at pos
  have zero := diff_height hp hq shared x.val
  rw [hx,zero_mul,height_def,height_def] at zero
  have perp : lorentz (p-q) x.val = 0 := by
    rw [lorentz_swap]
    unfold lorentz at *
    simp only [Pi.sub_apply]
    linarith only [zero]
  obtain ⟨le,eq⟩ := tangent_positive x (p-q) perp
  have hpos : 0 < lorentz (p-q) (p-q) := le.lt_of_ne (Ne.symm (mt eq ne))
  have H := diff_height hp hq shared (p-q)
  have he : height q (p-q) - height p (p-q) = lorentz (p-q) (p-q) := by
    simp only [height_def,lorentz,Pi.sub_apply]
    ring
  rw [he] at H
  have hf := pos_of_mul_pos_right (H ▸ hpos : 0 < a.coord h (p-q) i *
    (height q (n (a.label i)) - 1)) pos.le
  exact sub_neg.mp ((diff_height hp hq shared v).trans_lt (mul_neg_of_neg_of_pos hv hf))

end CFMPA.Kojima
