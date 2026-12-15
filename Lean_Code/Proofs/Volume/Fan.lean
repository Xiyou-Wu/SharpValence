import Lean_Code.Proofs.Volume.Parabolic
import Mathlib.Data.Prod.Lex

/-! R2 Lemma 7.2. Realize a noncollinear parabolic triangle by one
upper-half-plane triangle, up to a permutation of the three vertices. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set

def dK (z : H) (v : XY) : XY := (v.1,2*z.val.1*v.1+2*z.val.2*v.2)

theorem triple (x : Fin 3 → XY) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    fan (x i) (x j) (x k) = convexHull ℝ (range x) := by
  unfold fan
  congr 1
  ext y
  simp only [mem_insert_iff,mem_singleton_iff,mem_range]
  refine ⟨?_,?_⟩
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨l,rfl⟩
  have H : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → k ≠ i → l = i ∨ l = j ∨ l = k := by decide
  rcases H i j k l hij hjk hki with rfl|rfl|rfl <;> simp

end CFMPA.Dir

namespace CFMPA.HalfPlane.Triangle
open CFMPA.Dir Real Set Parabolic Arc

theorem fan_sorted (t : Triangle) :
    t.points = {z | 0 < z.2 ∧ K z ∈ fan (liftK (t.vertex 0)) (liftK (t.vertex 1))
      (liftK (t.vertex 2))} := by
  ext z
  simp only [mem_setOf_eq]
  by_cases hp : 0 < z.2
  swap
  · exact iff_of_false (fun h => hp (t.positive h)) (fun h => hp h.1)
  rw [and_iff_right hp]
  cases t with
  | left A B C e h r =>
    have ac := e.trans_lt r
    have hg : (A.link C).Covers A.x C.x :=
      covers_of_endpoints (by simpa using A.pos) (by rw [A.right _ ac]; exact C.pos)
    have hh : (B.link C).Covers A.x C.x :=
      covers_of_endpoints (by rw [e,B.left]; exact B.pos) (by rw [B.right _ r]; exact C.pos)
    simp only [points,vertex,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,fan]
    apply vertical hg hh ac (by rw [A.left,e,B.left]; exact h.le)
      (by rw [A.right _ ac,B.right _ r]) _ hp
    have ha := point_line A (A.link C) (A.left C)
    have hb := point_line B (B.link C) (B.left C)
    have hc := point_line C (A.link C) (A.right _ ac)
    have hd := point_line C (B.link C) (B.right _ r)
    rw [← ha,e,← hb,← hc,← hd]
    simp
  | right A B C e h r =>
    have ac := r.trans_eq e
    have hg : (A.link B).Covers A.x B.x :=
      covers_of_endpoints (by simpa using A.pos) (by rw [A.right _ r]; exact B.pos)
    have hh : (A.link C).Covers A.x B.x :=
      covers_of_endpoints (by simpa using A.pos) (by rw [e,A.right _ ac]; exact C.pos)
    simp only [points,vertex,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,fan]
    apply vertical hg hh r (by simp) (by rw [A.right _ r,e,A.right _ ac]; exact h.le) _ hp
    rw [← point_line A _ (A.left B),← point_line A _ (A.left C),
      ← point_line B _ (A.right _ r),e,← point_line C _ (A.right _ ac)]
    simp
  | proper A B C ab bc nc =>
    have ac := ab.trans bc
    have hg : (A.link B).Covers A.x B.x :=
      covers_of_endpoints (by simpa using A.pos) (by rw [A.right _ ab]; exact B.pos)
    have hh : (B.link C).Covers B.x C.x :=
      covers_of_endpoints (by simpa using B.pos) (by rw [B.right _ bc]; exact C.pos)
    have hk : (A.link C).Covers A.x C.x :=
      covers_of_endpoints (by simpa using A.pos) (by rw [A.right _ ac]; exact C.pos)
    simp only [points,vertex,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    change _ ↔ K z ∈ fan (liftK A.toH) (liftK B.toH) (liftK C.toH)
    rw [point_line A _ (A.left B),point_line B _ (A.right _ ab),point_line C _ (B.right _ bc)]
    exact Parabolic.proper ab bc hg hh hk (by simp) (by rw [A.right _ ab,B.left])
      (by rw [B.right _ bc,A.right _ ac]) hp

theorem fan_eq (t : Triangle) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    t.points = {z | 0<z.2 ∧ K z ∈ fan (liftK (t.vertex i)) (liftK (t.vertex j)) (liftK (t.vertex k))} := by
  rw [fan_sorted,triple (fun i => liftK (t.vertex i)) (i:=0) (j:=1) (k:=2) (by decide)
    (by decide) (by decide),triple (fun i => liftK (t.vertex i)) hij hjk hki]

end CFMPA.HalfPlane.Triangle

namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Parabolic

private theorem reorder (x : Fin 3 → H) :
    ∃ e : Equiv.Perm (Fin 3), toLex (x (e 0)).val ≤ toLex (x (e 1)).val ∧
      toLex (x (e 1)).val ≤ toLex (x (e 2)).val := by
  let f := fun i => toLex (x i).val
  rcases le_total (f 0) (f 1) with a|a
  · rcases le_total (f 1) (f 2) with b|b
    · exact ⟨Equiv.refl _,a,b⟩
    rcases le_total (f 0) (f 2) with c|c
    · exact ⟨Equiv.swap 1 2,c,b⟩
    exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1),c,a⟩
  rcases le_total (f 0) (f 2) with b|b
  · exact ⟨Equiv.swap 0 1,a,b⟩
  rcases le_total (f 1) (f 2) with c|c
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),c,b⟩
  exact ⟨Equiv.swap 0 2,c,a⟩

private theorem perm_det (x : Fin 3 → XY) (h : det (x 1-x 0) (x 2-x 0) ≠ 0)
    (e : Equiv.Perm (Fin 3)) : det (x (e 1) - x (e 0)) (x (e 2) - x (e 0)) ≠ 0 := by
  have H : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨ (i=2 ∧ j=0 ∧ k=1) ∨
      (i=0 ∧ j=2 ∧ k=1) ∨ (i=1 ∧ j=0 ∧ k=2) ∨ (i=2 ∧ j=1 ∧ k=0) := by intro i j k; omega
  intro g
  apply h
  rcases H (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rw [a,b,c] at g <;> simp only [det,Prod.fst_sub,Prod.snd_sub] at g ⊢ <;> linarith only [g]

private theorem construct (A B C : Vertex)
    (hab : toLex A.toH.val ≤ toLex B.toH.val) (hbc : toLex B.toH.val ≤ toLex C.toH.val)
    (h : det (liftK B.toH - liftK A.toH) (liftK C.toH - liftK A.toH) ≠ 0) :
    ∃ t : Triangle, t.vertex 0 = A.toH ∧ t.vertex 1 = B.toH ∧ t.vertex 2 = C.toH := by
  rw [Prod.Lex.toLex_le_toLex] at hab hbc
  change A.x < B.x ∨ A.x = B.x ∧ A.y ≤ B.y at hab
  change B.x < C.x ∨ B.x = C.x ∧ B.y ≤ C.y at hbc
  rcases hab with ab|⟨e,hl⟩
  · rcases hbc with bc|⟨e,hl⟩
    · have nc : B.y ≠ (A.link C).height B.x := by
        intro he
        apply h
        rw [point_line A _ (A.left C),point_line B _ he.symm,point_line C _ (A.right _ (ab.trans bc))]
        simp only [chord,line,det,Prod.fst_sub,Prod.snd_sub]
        ring
      exact ⟨.proper A B C ab bc nc,rfl,rfl,rfl⟩
    have hu : B.y < C.y := hl.lt_of_ne (by
      intro he
      apply h
      simp [det,liftK,K,Vertex.toH,e,he,mul_comm])
    exact ⟨.right A B C e hu ab,rfl,rfl,rfl⟩
  have hu : A.y < B.y := hl.lt_of_ne (by
    intro he
    apply h
    simp [det,liftK,K,Vertex.toH,e,he])
  rcases hbc with bc|⟨f,_⟩
  · exact ⟨.left A B C e hu bc,rfl,rfl,rfl⟩
  exact (h (by simp [det,liftK,K,Vertex.toH,e,f])).elim

theorem fan_triangle (x : Fin 3 → H)
    (h : det (liftK (x 1) - liftK (x 0)) (liftK (x 2) - liftK (x 0)) ≠ 0) :
    ∃ t : Triangle, ∃ e : Equiv.Perm (Fin 3),
      t.points = {z | 0<z.2 ∧ K z ∈ fan (liftK (x 0)) (liftK (x 1)) (liftK (x 2))} ∧
      (∀ i, Triangle.vertex t (e i) = x i) := by
  obtain ⟨e,a,b⟩ := reorder x
  let v (i : Fin 3) : Vertex := ⟨(x (e i)).val.1,(x (e i)).val.2,(x (e i)).property⟩
  obtain ⟨t,h0,h1,h2⟩ := construct (v 0) (v 1) (v 2) a b (perm_det (liftK ∘ x) h e)
  have he (i) : t.vertex (e.symm i) = x i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    fin_cases j
    · exact h0
    · exact h1
    exact h2
  refine ⟨t,e.symm,?_,he⟩
  rw [t.fan_eq (i:=e.symm 0) (j:=e.symm 1) (k:=e.symm 2) (e.symm.injective.ne (by decide))
    (e.symm.injective.ne (by decide)) (e.symm.injective.ne (by decide)),he,he,he]

end CFMPA.Dir

