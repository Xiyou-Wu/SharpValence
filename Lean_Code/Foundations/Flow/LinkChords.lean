import Lean_Code.Foundations.Flow.LinkCurvature

/-! Local flagness and exclusion of induced squares and pentagons.
    All three conclusions apply in actual links, with no supplied
    no-identification or embedding hypothesis. -/
namespace CFMP7.Flow.Curvature
open Ball Combinatorics
open scoped Classical
noncomputable section
variable {V : Type} {x a b c d e : V} {D : Ball.Complex V}

def small (D : Ball.Complex V) (x i j k : V) : ℤ :=
  if j = k then 0 else if sectors D x i j k then 1 else 2

theorem small_gauge (D : Ball.Complex V) (x : V) : Gauge (small D x) := by
  constructor
  · intro i j
    simp [small]
  intro i j k l
  by_cases h : j = k
  · subst k
    simp [small]
  by_cases h' : k = l
  · subst l
    simp [small]
  unfold small
  rw [if_neg h,if_neg h']
  split_ifs <;> norm_num

theorem Good.small (h : Good D x) : SimpleBound (face D x) (small D x) :=
  h _ (small_gauge _ _) (by
    intro i j k ht
    simp [Curvature.small,ht,ht.2.2.2.2.2.1])

theorem Good.filled (h : Good D x) (ab : face D x a b) (bc : face D x b c)
    (ca : face D x c a) : sectors D x a b c := by
  have t := Track.cons (f:=Curvature.small D x) ab
    (.cons bc (.cons ca (.nil ab)))
  have nd : [b,c,a].Nodup := by simp [bc.2.2.1,ab.2.2.1.symm,ca.2.2.1]
  have hu := h.small t nd (by simp)
  have hc : ∀ i j k, j ≠ k → 1 ≤ Curvature.small D x i j k := by
    intro i j k hj
    unfold Curvature.small
    rw [if_neg hj]
    split <;> norm_num
  have h1 := hc b a c ca.2.2.1.symm
  have h2 := hc c b a ab.2.2.1.symm
  by_contra hn
  have he : Curvature.small D x a c b = 2 := by
    have hh : ¬sectors D x a c b := by
      simp only [sectors,and_assoc,and_comm,and_left_comm,ne_comm] at hn ⊢
      exact hn
    simp [Curvature.small,bc.2.2.1.symm,hh]
  norm_num at hu
  omega

theorem small_gap (i : V) (ne : a ≠ b) (hn : ¬face D x a b) :
    small D x i a b = 2 := by
  have hh : ¬sectors D x i a b := by
    rintro ⟨_,u,v,_,_,w,t,ht,hx,_,ha,hb⟩
    exact hn ⟨u,v,w,t,ht,⟨hx,ha⟩,hb⟩
  simp [small,ne,hh]

theorem Good.square (h : Good D x) (ab : face D x a b) (bc : face D x b c)
    (cd : face D x c d) (da : face D x d a) (ac : a ≠ c) (bd : b ≠ d) :
    face D x a c ∨ face D x b d := by
  have t := Track.cons (f:=Curvature.small D x) ab
    (.cons bc (.cons cd (.cons da (.nil ab))))
  have nd : [b,c,d,a].Nodup := by
    simp [bc.2.2.1,bd,ab.2.2.1.symm,cd.2.2.1,ac.symm,da.2.2.1]
  have hu := h.small t nd (by simp)
  by_contra! hn
  rw [small_gap _ ac hn.1,small_gap _ bd hn.2,
    small_gap _ ac.symm (fun e => hn.1 (edge_symm e)),
    small_gap _ bd.symm (fun e => hn.2 (edge_symm e))] at hu
  norm_num at hu

theorem Good.pentagon (h : Good D x) (ab : face D x a b) (bc : face D x b c)
    (cd : face D x c d) (de : face D x d e) (ea : face D x e a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (da : d ≠ a) (eb : e ≠ b) :
    face D x a c ∨ face D x b d ∨ face D x c e ∨ face D x d a ∨ face D x e b := by
  have t := Track.cons (f:=Curvature.small D x) ab
    (.cons bc (.cons cd (.cons de (.cons ea (.nil ab)))))
  have nd : [b,c,d,e,a].Nodup := by
    simp [bc.2.2.1,bd,eb.symm,ab.2.2.1.symm,cd.2.2.1,ac.symm,ce,de.2.2.1,da,ea.2.2.1]
  have hu := h.small t nd (by simp)
  by_contra! hn
  obtain ⟨h1,h2,h3,h4,h5⟩ := hn
  rw [small_gap _ ac h1,small_gap _ bd h2,small_gap _ ce h3,small_gap _ da h4,
    small_gap _ eb h5] at hu
  norm_num at hu

end
end CFMP7.Flow.Curvature
