import Lean_Code.Foundations.Combinatorics.Growing

/-! A sequence of sectors with matching third vertices is consistently
    oriented. Swapping the axis once suffices, independently of the
    level representative. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Equiv

variable {V : Type} {t w : Tet V} {D : Ball.Complex V} {x y a b : V}

def EvenOrder (t w : Tet V) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), Perm.sign σ = 1 ∧ t ∘ σ = w

theorem EvenOrder.det (h : EvenOrder t w) (p : V → V3) : A p w = A p t := by
  let M := Matrix.of (fun i => normal (p (t i)))
  obtain ⟨σ,hs,rfl⟩ := h
  have H (s : Tet V) : A p s = (Matrix.of (fun i => normal (p (s i)))).det := by
    unfold A det4
    congr 1
    ext i j
    fin_cases i <;> rfl
  rw [H,H]
  change (M.submatrix σ id).det = M.det
  rw [Matrix.det_permute,hs]
  simp

theorem EvenOrder.first (h : EvenOrder t ![x,y,a,b]) : oriented t x y a := by
  obtain ⟨σ,hs,e⟩ := h
  exact ⟨σ,hs,congrFun e 0,congrFun e 1,congrFun e 2⟩

theorem EvenOrder.last (h : EvenOrder t ![x,y,a,b]) : oriented t y x b := by
  obtain ⟨σ,hs,e⟩ := h
  refine ⟨σ * (swap 0 1 * swap 2 3),?_,?_,?_,?_⟩
  · rw [map_mul,map_mul,hs,Perm.sign_swap (by decide),Perm.sign_swap (by decide),
      neg_mul_neg,one_mul,one_mul]
  · rw [Perm.mul_apply,show ((swap 0 1 * swap 2 3 : Equiv.Perm (Fin 4)) 0) = 1 by decide]
    exact congrFun e 1
  · rw [Perm.mul_apply,show ((swap 0 1 * swap 2 3 : Equiv.Perm (Fin 4)) 1) = 0 by decide]
    exact congrFun e 0
  · rw [Perm.mul_apply,show ((swap 0 1 * swap 2 3 : Equiv.Perm (Fin 4)) 2) = 3 by decide]
    exact congrFun e 3

theorem EvenOrder.cases_axis (ht : Function.Injective t)
    (hr : Set.range ![x,y,a,b] = Set.range t) :
    EvenOrder t ![x,y,a,b] ∨ EvenOrder t ![y,x,a,b] := by
  let s : Tet V := ![x,y,a,b]
  have H (i : Fin 4) : ∃ j, t j = s i := by
    change s i ∈ Set.range t
    rw [← hr]
    exact ⟨i,rfl⟩
  choose f hf using H
  have hsurj : Function.Surjective f := by
    intro j
    have hh : t j ∈ Set.range s := hr.symm ▸ (Set.mem_range_self j)
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,ht ((hf i).trans hi)⟩
  let σ := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
  have he : t ∘ σ = s := funext hf
  rcases Int.units_eq_one_or (Perm.sign σ) with hp|hp
  · exact Or.inl ⟨σ,hp,he⟩
  · right
    refine ⟨σ * swap 0 1,?_,?_⟩
    · rw [map_mul,hp,Perm.sign_swap (by decide),neg_mul_neg,one_mul]
    · change (t ∘ σ) ∘ swap 0 1 = _
      rw [he]
      funext i
      fin_cases i <;> rfl

variable [Fintype V] {k : ℕ}

theorem consistent_ring (hq : Qualified D)
    (T : Fin k → Tet V) (ht : ∀ i, T i ∈ D.blocks) (inj : Function.Injective T)
    (z : Fin (k+1) → V)
    (hr : ∀ i : Fin k, Set.range ![x,y,z i.castSucc,z i.succ] = Set.range (T i)) :
    (∀ i : Fin k, EvenOrder (T i) ![x,y,z i.castSucc,z i.succ]) ∨
    (∀ i : Fin k, EvenOrder (T i) ![y,x,z i.castSucc,z i.succ]) := by
  have c (i) := EvenOrder.cases_axis (D.simple _ (ht i)) (hr i)
  cases k with
  | zero => exact Or.inl (fun i => Fin.elim0 i)
  | succ k =>
    rcases c 0 with h|h
    · left
      intro j
      refine Fin.induction h ?_ j
      intro i ih
      apply (c i.succ).resolve_right
      intro bad
      exact hq.2.2.1 _ (ht _) _ (ht _) (inj.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne)
        y x _ ih.last bad.first
    · right
      intro j
      refine Fin.induction h ?_ j
      intro i ih
      apply (c i.succ).resolve_left
      intro bad
      exact hq.2.2.1 _ (ht _) _ (ht _) (inj.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne)
        x y _ ih.last bad.first

end CFMP7.Combinatorics

