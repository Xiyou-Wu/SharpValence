import Lean_Code.Foundations.Winding.RelativeIncidence

/-! R1 §2. Sum a closed edge cochain in the link of one endpoint.
The inner star contributes one directed edge per incident block. -/
noncomputable section
namespace CFMP7.Winding
open Ball Ball.StarBlock Equiv Finset Relative
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {u v : V} {t : Tet V}

private def fan (v : V) (f : V → V → ℝ) (t : Tet V) : ℝ :=
  ∑ a, ∑ b, contribution t v b a * f a b

private theorem fan_order (f : V → V → ℝ) (ht : Function.Injective t)
    (σ : Perm (Fin 4)) (hs : Perm.sign σ = 1) (hv : t (σ 1) = v) :
    let w := t (σ 0)
    let a := t (σ 2)
    let b := t (σ 3)
    fan v f t = f w a + f a b + f b w := by
  intro w a b
  have hw : oriented t v a w := rotate ⟨σ,hs,rfl,hv,rfl⟩
  have ha : oriented t v b a := by
    refine ⟨σ * (swap 0 1 * swap 1 3),?_,hv,rfl,rfl⟩
    rw [map_mul,map_mul,hs,Perm.sign_swap (by decide),Perm.sign_swap (by decide),
      neg_mul_neg,one_mul,one_mul]
  have hb : oriented t v w b := by
    refine ⟨σ * (swap 0 1 * swap 2 3),?_,hv,rfl,rfl⟩
    rw [map_mul,map_mul,hs,Perm.sign_swap (by decide),Perm.sign_swap (by decide),
      neg_mul_neg,one_mul,one_mul]
  have e {i j} (h : oriented t v i j) :
      ∑ z, contribution t v z j * f j z = f j i := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [contribution,h]
    · intro z _ hz
      have hh : ¬oriented t v z j :=
        fun g => hz (oriented_unique ht (rotate (rotate g)) (rotate (rotate h)))
      simp [contribution,hh]
  have nwa : w ≠ a := ht.ne (σ.injective.ne (by decide))
  have nwb : w ≠ b := ht.ne (σ.injective.ne (by decide))
  have nab : a ≠ b := ht.ne (σ.injective.ne (by decide))
  unfold fan
  rw [← sum_subset (subset_univ ({w,a,b} : Finset V))]
  · rw [sum_insert (by simp [nwa,nwb]),sum_insert (by simp [nab]), sum_singleton,
      e hw,e ha,e hb,add_assoc]
  · intro j _ hj
    apply sum_eq_zero
    intro k _
    have hh : ¬oriented t v k j := by
      rintro ⟨τ,_,h₁,_,rfl⟩
      obtain ⟨i,hi⟩ := σ.surjective (τ 2)
      fin_cases i
      · exact hj (by rw [← hi]; exact mem_insert_self _ _)
      · exact (by decide : (0:Fin 4) ≠ 2) (τ.injective (ht
          (h₁.trans (hv.symm.trans (congrArg t hi)))))
      · exact hj (by rw [← hi]; exact mem_insert_of_mem (mem_insert_self _ _))
      · exact hj (by rw [← hi]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    simp [contribution,hh]

private def eraseAxis (u : V) (f : V → V → ℝ) (a b : V) :=
  if a = u ∨ b = u then 0 else f a b

private theorem fan_inner (hi : inner D u v) (f : V → V → ℝ) (s : StarBlock D u v) :
    fan v (eraseAxis u f) s.val = f (plus hi.1 s).val (minus hi.1 s).val := by
  have he := s.ends hi.1
  have e := fan_order (eraseAxis u f) (D.simple _ s.mem) _ he.1 he.2.2
  dsimp only at e
  rw [he.2.1] at e
  let a := plus hi.1 s
  let b := minus hi.1 s
  change _ = eraseAxis u f u a.val + eraseAxis u f a.val b.val + eraseAxis u f b.val u at e
  have ha := (mem_link.mp a.property).2.1
  have hb := (mem_link.mp b.property).2.1
  simpa [eraseAxis,ha.symm,hb.symm] using e

private theorem fan_other (f : V → V → ℝ) (skew : ∀ a b, f a b = -f b a)
    (closed : ∀ a b c, a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ u → c ≠ v →
      face D a b c → f a b = f a c + f c b)
    (ht : t ∈ D.blocks) (hn : ¬contains t u v) : fan v (eraseAxis u f) t = 0 := by
  by_cases hv : v ∈ Set.range t
  swap
  · apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    have h : ¬oriented t v j i := by
      rintro ⟨σ,_,e,_⟩
      exact hv ⟨_,e⟩
    simp [contribution,h]
  have hu (i) : t i ≠ u := fun h => hn ⟨⟨_,h⟩,hv⟩
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨σ,hs,_,h1⟩ := order_pair hj
  have hσ := (D.simple _ ht).comp σ.injective
  have e : t (σ 1) = v := (congrArg t h1).trans hi
  rw [fan_order _ (D.simple _ ht) σ hs e]
  simp only [eraseAxis,hu,or_self,if_false]
  have ne (a b : Fin 4) (h : a ≠ b) : t (σ a) ≠ t (σ b) := hσ.ne h
  have nv (k : Fin 4) (h : k ≠ 1) : t (σ k) ≠ v := e ▸ ne k 1 h
  have hf : face D (t (σ 0)) (t (σ 2)) (t (σ 3)) :=
    ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), t,ht,⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩
  linarith only [closed _ _ _ (hu _) (nv _ (by decide : (0:Fin 4) ≠ 1))
    (hu _) (nv _ (by decide : (2:Fin 4) ≠ 1)) (hu _) (nv _ (by decide : (3:Fin 4) ≠ 1)) hf,
    skew (t (σ 0)) (t (σ 3)), skew (t (σ 2)) (t (σ 3))]

private def internalFan (D : Ball.Complex V) (v : V) (f : V → V → ℝ) (a b : V) : ℝ :=
  if face D v b a ∧ ¬outer D v b a then f a b else 0

private theorem fan_cancel (D : Ball.Complex V) (u v : V)
    (f : V → V → ℝ) (skew : ∀ a b, f a b = -f b a) :
    ∑ a, ∑ b, internalFan D v (eraseAxis u f) a b = 0 := by
  let g := internalFan D v (eraseAxis u f)
  have he (a b) : g a b = -g b a := by
    have hc : face D v b a ∧ ¬outer D v b a ↔ face D v a b ∧ ¬outer D v a b := by
      unfold outer face contains
      simp only [and_assoc,and_left_comm,and_comm,ne_comm]
    unfold g internalFan eraseAxis
    simp only [hc, or_comm]
    split_ifs <;> first | exact skew a b | simp
  have hh : ∑ a, ∑ b, g a b = -(∑ a, ∑ b, g a b) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => he a b
  change ∑ a, ∑ b, g a b = 0
  linarith

private theorem fan_split (hq : Qualified D) (hi : inner D u v) (f : V → V → ℝ) (a b : V) :
    (∑ t ∈ D.blocks, contribution t v b a * eraseAxis u f a b) =
      (if outer D v b a ∧ ∃ t ∈ D.blocks, oriented t v b a then f a b else 0) +
      internalFan D v (eraseAxis u f) a b := by
  have one (h : ∃ t ∈ D.blocks, oriented t v b a) :
      ∑ t ∈ D.blocks, contribution t v b a * eraseAxis u f a b = eraseAxis u f a b := by
    obtain ⟨t,ht,ho⟩ := h
    rw [sum_eq_single_of_mem t ht]
    · simp [contribution,ho]
    · intro s hs ne
      simp [contribution,hq.2.2.1 _ ht _ hs ne.symm _ _ _ ho]
  unfold internalFan
  by_cases he : ∃ t ∈ D.blocks, oriented t v b a
  · rw [one he]
    by_cases ho : outer D v b a
    · have hne : ¬ (a = u ∨ b = u) := by
        rintro (rfl|rfl)
        · apply hi.2.2
          refine ⟨b,?_⟩
          unfold outer face contains at ho ⊢
          simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
          exact ho
        · apply hi.2.2
          refine ⟨a,?_⟩
          unfold outer face contains at ho ⊢
          simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
          exact ho
      simp [ho,he,eraseAxis,hne]
    obtain ⟨t,ht,oh⟩ := he
    simp [ho,oriented_face ht oh]
  · have hn : ¬(face D v b a ∧ ¬outer D v b a) :=
      fun h => he (inner_oriented hq h.1 h.2)
    rw [if_neg (fun h => he h.2),if_neg hn,zero_add]
    apply sum_eq_zero
    intro t ht
    simp [contribution,show ¬oriented t v b a from fun ho => he ⟨t,ht,ho⟩]

theorem star_sum (hq : Qualified D) (hi : inner D u v) (f : V → V → ℝ)
    (skew : ∀ a b, f a b = -f b a)
    (closed : ∀ a b c, a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ u → c ≠ v →
      face D a b c → f a b = f a c + f c b) :
    (∑ t : StarBlock D u v, f (StarBlock.plus hi.1 t).val (StarBlock.minus hi.1 t).val) =
    ∑ a, ∑ b, if outer D v b a ∧ ∃ t ∈ D.blocks, oriented t v b a then f a b else 0 := by
  let g := fan v (eraseAxis u f)
  calc
    _ = ∑ t : StarBlock D u v, g t.val :=
      sum_congr rfl fun t _ => (fan_inner hi f t).symm
    _ = ∑ t ∈ D.blocks.filter (fun t => contains t u v), g t := by
      exact sum_attach _ _
    _ = ∑ t ∈ D.blocks, g t := by
      apply sum_subset (filter_subset _ _)
      intro t ht hn
      exact fan_other f skew closed ht (fun h => hn (mem_filter.mpr ⟨ht,h⟩))
    _ = _ := by
      unfold g fan
      rw [sum_comm]
      conv_lhs =>
        arg 2
        ext a
        rw [sum_comm]
      simp_rw [fan_split hq hi f,sum_add_distrib]
      rw [fan_cancel D u v f skew,add_zero]

end CFMP7.Winding
