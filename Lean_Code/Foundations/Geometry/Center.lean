import Lean_Code.Foundations.Geometry.Normals
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! R1 §6. Recenter an ordinary block at an arbitrary point. When a
    truncating plane contains that point, its inward side is coordinate 3 ≥ 0. -/
noncomputable section
namespace CFMP7.Frame
open Realization Spec

def pole : V4 := ![1,0,0,0]
def south : V4 := ![0,0,0,-1]

theorem symm (u v : V4) : lorentz u v = lorentz v u := by unfold lorentz; ring

theorem sub_smul (x y z : V4) (t : ℝ) :
    lorentz (x - t • y) z = lorentz x z - t * lorentz y z := by
  simp [lorentz]
  ring

def mirror (n : V4) : V4 →ₗ[ℝ] V4 where
  toFun x := x - (2*lorentz x n / lorentz n n) • n
  map_add' x y := by
    have H : lorentz (x+y) n = lorentz x n + lorentz y n := by simp [lorentz]; ring
    simp only [H,mul_add,add_div,add_smul]
    abel
  map_smul' t x := by
    have H : lorentz (t • x) n = t * lorentz x n := by simp [lorentz]; ring
    rw [H, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem mirror_inner (n x y : V4) :
    lorentz (mirror n x) (mirror n y) = lorentz x y := by
  by_cases hn : lorentz n n = 0
  · simp [mirror,hn]
  simp only [mirror, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sub_smul, symm x _, sub_smul, symm n (_ - _), sub_smul, symm y x, symm n x]
  field_simp
  ring

theorem mirror_twice (n x : V4) : mirror n (mirror n x) = x := by
  by_cases hn : lorentz n n = 0
  · simp [mirror,hn]
  simp only [mirror, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sub_smul, div_mul_cancel₀ _ hn, show lorentz x n - 2*lorentz x n = -lorentz x n by ring,
    mul_neg, neg_div, neg_smul]
  abel

theorem mirror_to (x y : V4) (h : lorentz x x = lorentz y y)
    (hn : lorentz (x-y) (x-y) ≠ 0) : mirror (x-y) x = y := by
  have he : 2*lorentz x (x-y) = lorentz (x-y) (x-y) := by
    unfold lorentz at h ⊢
    simp only [Pi.sub_apply]
    linarith only [h]
  simp [mirror, he, hn]

theorem mirror_equiv (n : V4) : Function.Bijective (mirror n) :=
  (show Function.Involutive (mirror n) from mirror_twice n).bijective

def boost (u : V4) := -(mirror (u - (-pole)))

theorem boost_inner (u x y : V4) :
    lorentz (boost u x) (boost u y) = lorentz x y := by
  have h (x y : V4) : lorentz (-x) (-y) = lorentz x y := by simp [lorentz]
  simp only [boost, LinearMap.neg_apply, h, mirror_inner]

theorem boost_center {u : V4} (hu : lorentz u u = -1) (hp : 0 < u 0) :
    boost u u = pole := by
  have h : lorentz u u = lorentz (-pole) (-pole) := by rw [hu]; simp [lorentz,pole]
  have hn : lorentz (u - (-pole)) (u - (-pole)) ≠ 0 := by
    rw [lorentz_sub, hu]
    simp [lorentz,pole]
    linarith only [hp]
  rw [boost, LinearMap.neg_apply, mirror_to u (-pole) h hn, neg_neg]

theorem boost_bijective (u : V4) : Function.Bijective (boost u) := by
  have h : Function.Bijective (fun x : V4 => -x) := neg_involutive.bijective
  exact h.comp (mirror_equiv _)

theorem align_south {v : V4} (hv : lorentz v v = 1) (hv0 : v 0 = 0) :
    mirror (v-south) pole = pole ∧ mirror (v-south) v = south := by
  constructor
  · simp [mirror,lorentz,pole,south,hv0]
  by_cases hh : v = south
  · simp [hh,mirror,lorentz]
  apply mirror_to
  · rw [hv]
    simp [lorentz,south]
  intro hz
  simp [lorentz,hv0,south] at hz
  apply hh
  funext j
  fin_cases j <;> simp [south,hv0] <;> nlinarith only [hz, sq_nonneg (v 1),
    sq_nonneg (v 2), sq_nonneg (v 3+1)]

variable {A : Realization.Gram}

theorem centered (h : Ordinary A) (x : Piece A) :
    ∃ e : Vec ≃ₗ[ℝ] V4, (∀ u v, lorentz (e u) (e v) = form A u v) ∧
      e (Realization.normalize A x.val) = pole ∧
      ∀ i, row A x.val i = 0 → ∀ u, e u 3 = -row A u i := by
  let B := boost (embed A x)
  let F := B.comp (linear (slots A))
  have hi : Function.Injective (linear (slots A)) :=
    coords_injective (slots_pos A) h
  have hb : Function.Bijective F :=
    (boost_bijective _).comp ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have hf (u v : Vec) : lorentz (F u) (F v) = form A u v :=
    (boost_inner _ _ _).trans (coords_form h _ _)
  have hc : F (Realization.normalize A x.val) = pole :=
    boost_center (hyperboloid h x).1 (hyperboloid h x).2
  by_cases ht : ∃ i, row A x.val i = 0
  · obtain ⟨i,hi⟩ := ht
    let v := F (Pi.single i 1)
    have hv : lorentz v v = 1 := by
      rw [show v = F _ from rfl, hf]
      simp [form,row,Pi.single_apply,ite_mul,A.diag]
    have hz : v 0 = 0 := by
      have he := hf (Pi.single i 1) (Realization.normalize A x.val)
      rw [hc, show F _ = v from rfl] at he
      simp [lorentz,pole,form,Pi.single_apply,ite_mul,Realization.normalize,row_scale,hi] at he
      exact he
    obtain ⟨hp,hs⟩ := align_south hv hz
    let R := mirror (v-south)
    refine ⟨LinearEquiv.ofBijective (R.comp F) ((mirror_equiv _).comp hb),
      fun u w => (mirror_inner _ _ _).trans (hf u w), ?_, ?_⟩
    · change R (F _) = pole
      rw [hc]
      exact hp
    · intro j hj u
      have eq : i = j := by
        by_contra hn
        exact disjoint_cuts x.property hn hi hj
      subst j
      have ee : lorentz (R v) (R (F u)) = form A (Pi.single i 1) u :=
        (mirror_inner _ _ _).trans (hf _ _)
      change R (F u) 3 = _
      rw [show R v = south from hs] at ee
      simp [lorentz,south,form,Pi.single_apply,ite_mul] at ee
      linarith only [ee]
  · exact ⟨LinearEquiv.ofBijective F hb, hf, hc, fun i hi => (ht ⟨i,hi⟩).elim⟩

end CFMP7.Frame

