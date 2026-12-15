import Lean_Code.Foundations.Winding.SphereEdges

/-! R1 68–76. Centering the tangencies puts the origin strictly on the
interior side of every marked supporting triangle. -/
namespace CFMP7.Winding
open Ball Spec
noncomputable section

def lastRow (u v w : V4) : V4 →ₗ[ℝ] ℝ where
  toFun x := det4 u v w x
  map_add' x y := by
    let M := Matrix.of ![u,v,w,(0:V4)]
    have he (z : V4) : M.updateRow 3 z = Matrix.of ![u,v,w,z] := by
      ext i j
      fin_cases i <;> simp [Matrix.updateRow, M]
    simpa only [he] using Matrix.det_updateRow_add M 3 x y
  map_smul' a x := by
    let M := Matrix.of ![u,v,w,(0:V4)]
    have he (z : V4) : M.updateRow 3 z = Matrix.of ![u,v,w,z] := by
      ext i j
      fin_cases i <;> simp [Matrix.updateRow, M]
    simpa only [he, RingHom.id_apply, smul_eq_mul] using Matrix.det_updateRow_smul M 3 a x

theorem lift_chord {x y : V3} {a b : ℝ} (h : a+b = 1) :
    Ball.lift (chord x y a b) = a • Ball.lift x + b • Ball.lift y := by
  ext i
  fin_cases i <;> simp [Ball.lift, chord, h]

variable {V E : Type} [Fintype E] {p : V → V3}

/-- Incidence uses actual marked contacts. An edge may be enumerated twice. -/
structure Centered (p : V → V3) (e : E → V × V) (r : E → V3) : Prop where
  tangent : ∀ i, Tangent (p (e i).1) (p (e i).2) (r i)
  full : ∀ x, ∃ i, (e i).1 = x ∨ (e i).2 = x
  sum : ∑ i, r i = 0

theorem Centered.interior {e : E → V × V} {r : E → V3} (h : Centered p e r)
    (F : V4 →ₗ[ℝ] ℝ) (h0 : ∀ x, 0 ≤ F (Ball.lift (p x)))
    (hp : ∃ x, 0 < F (Ball.lift (p x))) : 0 < F (Ball.lift 0) := by
  have hc : ∑ i, Ball.lift (r i) = (Fintype.card E : ℝ) • Ball.lift 0 := by
    have hs (k : Fin 3) : (∑ i, r i k) = 0 := by
      simpa [Finset.sum_apply] using congrFun h.sum k
    ext j
    fin_cases j <;> simp [Finset.sum_apply, Ball.lift, hs]
  have hsum : ∑ i, F (Ball.lift (r i)) = (Fintype.card E : ℝ) * F (Ball.lift 0) := by
    rw [← map_sum, hc, map_smul, smul_eq_mul]
  have hn (i : E) : 0 ≤ F (Ball.lift (r i)) := by
    obtain ⟨a,b,ha,hb,hs,hr,_⟩ := h.tangent i
    rw [hr, lift_chord hs, map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg ha.le (h0 _)) (mul_nonneg hb.le (h0 _))
  obtain ⟨x,hx⟩ := hp
  obtain ⟨i,hi⟩ := h.full x
  have hstrict : 0 < F (Ball.lift (r i)) := by
    obtain ⟨a,b,ha,hb,hs,hr,_⟩ := h.tangent i
    rw [hr, lift_chord hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases hi with he|he
    · rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb.le (h0 _))
    · rw [he]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (h0 _)) (mul_pos hb hx)
  have ht := Finset.sum_pos' (fun j (_ : j ∈ Finset.univ) => hn j)
    ⟨i, Finset.mem_univ _, hstrict⟩
  rw [hsum] at ht
  exact pos_of_mul_pos_right ht (Nat.cast_nonneg _)

theorem Centered.side {e : E → V × V} {r : E → V3} (h : Centered p e r)
    (u v w : V4) (h0 : ∀ x, 0 ≤ det4 u v w (Ball.lift (p x)))
    (hp : ∃ x, 0 < det4 u v w (Ball.lift (p x))) :
    0 < det4 u v w (Ball.lift 0) :=
  h.interior (lastRow u v w) h0 hp

variable {D : Ball.Complex V}

def faceSide (p : V → V3) (x y z w : V) :=
  det4 (Ball.lift (p x)) (Ball.lift (p y)) (Ball.lift (p z)) (Ball.lift (p w))

/-- The order on the original labels determines the sign of all supporting faces.
A common negative sign will be reversed by a single point reflection. -/
def Facing (D : Ball.Complex V) (p : V → V3) :=
  ∀ t ∈ D.blocks, ∀ x y z, oriented t x y z → outer D x y z →
    (∀ w, 0 ≤ faceSide p x y z w) ∧
    ∀ w, w ≠ x → w ≠ y → w ≠ z → 0 < faceSide p x y z w

theorem facing_flip (h : ∀ t ∈ D.blocks, ∀ x y z, oriented t x y z → outer D x y z →
    (∀ w, faceSide p x y z w ≤ 0) ∧
    ∀ w, w ≠ x → w ≠ y → w ≠ z → faceSide p x y z w < 0) :
    Facing D (fun x => -p x) := by
  have he (x y z w : V) :
      faceSide (fun u => -p u) x y z w = -faceSide p x y z w := by
    unfold faceSide det4
    rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Ball.lift, Matrix.submatrix_apply,
      Fin.succAbove]
    ring
  intro t ht x y z ho hf
  obtain ⟨hl,hu⟩ := h t ht x y z ho hf
  exact ⟨fun w => by rw [he]; exact neg_nonneg.mpr (hl w),
    fun w a b c => by rw [he]; exact neg_pos.mpr (hu w a b c)⟩

theorem Tangent.neg {x y r : V3} (h : Tangent x y r) : Tangent (-x) (-y) (-r) := by
  obtain ⟨a,b,ha,hb,hs,hr,h1,h2⟩ := h
  refine ⟨a,b,ha,hb,hs,?_,?_,?_⟩
  · rw [hr]
    ext i
    simp [chord]
    ring
  · simpa [dot] using h1
  · simpa [dot] using h2

/-- Finite marked data needed from the centered polytope. The contact list may
enumerate ordered edges. There is no assumed angular or length information. -/
structure CenteredType (D : Ball.Complex V) (p : V → V3) (e : E → V × V) (r : E → V3) : Prop
    extends Centered p e r where
  exterior : ∀ x, 1 < dot (p x) (p x)
  incidence : ∀ x y, rim D x y → ∃ j, e j = (x,y)
  distinct : ∀ x y u v s, rim D x y → rim D u v →
    Tangent (p x) (p y) s → Tangent (p u) (p v) s → u = x ∨ u = y
  cone : EdgeCones D p

theorem CenteredType.reflect {e : E → V × V} {r : E → V3} (h : CenteredType D p e r) :
    CenteredType D (fun x => -p x) e (fun i => -r i) where
  tangent i := (h.tangent i).neg
  full := h.full
  sum := by simp [Finset.sum_neg_distrib, h.sum]
  exterior x := by simpa [dot] using h.exterior x
  incidence := h.incidence
  distinct x y u v s hx hu h1 h2 :=
    h.distinct _ _ _ _ (-s) hx hu (by simpa using h1.neg) (by simpa using h2.neg)
  cone := by
    intro x y hxy
    obtain ⟨s,w,hs,hw,he⟩ := h.cone x y hxy
    refine ⟨s,w,hs,hw,fun j => ?_⟩
    simp only [Pi.neg_apply, ← neg_sub', mul_neg, Finset.sum_neg_distrib, he]

theorem CenteredType.mesh {e : E → V × V} {r : E → V3} (h : CenteredType D p e r)
    (hf : Facing D p) : Mesh D p := by
  refine ⟨h.exterior, ?_, h.cone, ?_, h.distinct⟩
  · intro t ht x y z ho hb
    obtain ⟨hl,hu⟩ := hf t ht x y z ho hb
    refine ⟨h.toCentered.side _ _ _ hl ?_, hu⟩
    obtain ⟨σ,_,rfl,rfl,rfl⟩ := ho
    have hh := (D.simple t ht).comp σ.injective
    exact ⟨_,hu (t (σ 3)) (hh.ne (by decide)) (hh.ne (by decide)) (hh.ne (by decide))⟩
  · intro x y he
    obtain ⟨i,hi⟩ := h.incidence x y he
    exact ⟨r i, by simpa [hi] using h.tangent i⟩

def CenteredExistence : Prop :=
  ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Qualified D →
    ∃ (E : Type) (_ : Fintype E) (p : V → V3) (e : E → V × V) (r : E → V3),
      CenteredType D p e r ∧
        (Facing D p ∨ ∀ t ∈ D.blocks, ∀ x y z, oriented t x y z → outer D x y z →
          (∀ w, faceSide p x y z w ≤ 0) ∧
          ∀ w, w ≠ x → w ≠ y → w ≠ z → faceSide p x y z w < 0)

theorem packing_of_centered (h : CenteredExistence) : Packing := by
  apply packing_of_euclidean
  intro V _ D hd
  obtain ⟨E,_,p,e,r,hp,hf⟩ := h V D hd
  rcases hf with hf | hf
  · exact ⟨p,hp.mesh hf⟩
  · exact ⟨_,hp.reflect.mesh (facing_flip hf)⟩

end
end CFMP7.Winding
