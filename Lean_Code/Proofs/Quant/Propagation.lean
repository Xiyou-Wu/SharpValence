import Lean_Code.Proofs.Quant.Bilinear

/-! R2 §5. Preservation of the adjacency invariant and the 0.46 decay
bound, under the explicit row algorithm, with no bound assumed on length. -/
noncomputable section
namespace CFMPA.Quant.Rows
open Kind

def Bounded (m : ℝ) (u : Spoke) := u.ok ∧ u.x ≤ m ∧ u.y ≤ m

def Chain (m : ℝ) (us : List Spoke) :=
  us.IsChain Adj ∧ ∀ u ∈ us, Bounded m u

def Valid (m : ℝ) (xs : List (List Spoke)) := ∀ us ∈ xs, Chain m us

theorem Chain.good {m : ℝ} {us : List Spoke} (h : Chain m us) : Good us :=
  ⟨h.1,fun u hu => (h.2 u hu).1⟩

theorem share_bound {m a b : ℝ} {u : Spoke} {k : Kind} {l : Bool} (h : Bounded m u)
    (ha : 0 ≤ a) (hb : a ≤ 100*b) : Bounded (b*m) (u.share k a l) := by
  obtain ⟨⟨hx,hy⟩,hu,hv⟩ := h
  have hp : 0 ≤ b := by linarith
  simp only [Bounded,Spoke.ok,Spoke.share]
  exact ⟨⟨by positivity,by positivity⟩,
    by linarith [mul_le_mul_of_nonneg_right hb hx,mul_le_mul_of_nonneg_left hu hp],
    by linarith [mul_le_mul_of_nonneg_right hb hy,mul_le_mul_of_nonneg_left hv hp]⟩

theorem row_chain {m : ℝ} {u : Spoke} (h : Bounded m u) (b : Bool) :
    Chain (0.46*m) (row u b).all := by
  obtain ⟨k,x,y,l⟩ := u
  cases k <;> cases l <;> cases b <;>
    simp [Chain,row,Row.all,List.isChain_cons_cons,Adj,Inside,Spoke.share] <;>
    repeat' constructor
  all_goals
    obtain ⟨⟨hx,hy⟩,hu,hv⟩ := h
    dsimp at hx hy hu hv
    all_goals first | positivity | linarith

theorem merge_bound {m : ℝ} {u v : Spoke} (hu : Bounded m u) (hv : Bounded m v)
    (h : Adj u v) : Bounded (0.46*m) (merge (row u true).d (row v true).a) := by
  have hp := hu.1.1.trans hu.2.1
  obtain ⟨k,x,y,b⟩ := u
  obtain ⟨l,s,t,c⟩ := v
  obtain ⟨⟨hx,hy⟩,h₁,h₂⟩ := hu
  obtain ⟨⟨hs,ht⟩,h₃,h₄⟩ := hv
  cases k <;> cases l <;> simp [Adj,Inside] at h
  all_goals
    try subst b
    try subst c
    simp [Bounded,Spoke.ok,row,merge,Spoke.share] at *
    repeat' constructor
    all_goals first | positivity | linarith

theorem center_chain {m : ℝ} {us : List Spoke} (h : Chain m us) :
    Chain (0.46*m) (centerChild us) := by
  induction us with
  | nil => simp [centerChild,Chain]
  | cons u us ih =>
    have hu := h.2 u (by simp)
    have hr := row_chain hu true
    cases us with
    | nil => exact hr
    | cons v vs =>
      obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp h.1
      have hh := ih ⟨hc,fun w hw => h.2 w (List.mem_cons_of_mem u hw)⟩
      have hv := h.2 v (by simp)
      have hm := merge_bound hu hv ha
      obtain ⟨ys,e⟩ := two_first v vs
      rw [centerChild,e,Row.join]
      rw [e] at hh
      have hi (x : Spoke) : (row x true).b.k = I := by
        obtain ⟨k,x,y,l⟩ := x
        cases k <;> cases l <;> rfl
      have hj (w) (hw : (row u true).mid = some w) : w.k = I := by
        obtain ⟨k,x,y,l⟩ := u
        cases k <;> cases l <;> simp [row] at hw <;> subst w <;> rfl
      let z := merge (row u true).d (row v true).a
      have hz : Adj z (row v true).b :=
        ⟨Or.inr (hi v),Or.inl (Or.inr rfl),Or.inl (Or.inl (hi v))⟩
      have hy (w : Spoke) (hw : w.k = I) : Adj w z :=
        ⟨Or.inl hw,Or.inl (Or.inl hw),Or.inl (Or.inr rfl)⟩
      have hy' := hy _ (hi u)
      cases h' : (row u true).mid with
      | none =>
        simp only [Chain,Row.all,h',Option.toList_none,List.nil_append,List.isChain_cons_cons,
          List.forall_mem_cons] at hr hh ⊢
        exact ⟨⟨hr.1.1,hy',hz,hh.1.2⟩,hr.2.1,hr.2.2.1,hm,hh.2.2⟩
      | some w =>
        simp only [Chain,Row.all,h',Option.toList_some,List.cons_append,List.nil_append,
          List.isChain_cons_cons,List.forall_mem_cons] at hr hh ⊢
        exact ⟨⟨hr.1.1,hr.1.2.1,hy w (hj w h'),hz,hh.1.2⟩,hr.2.1,hr.2.2.1,hr.2.2.2.1,hm,hh.2.2⟩

theorem next_valid {m : ℝ} {xs : List (List Spoke)} (h : Valid m xs) :
    Valid (0.46*m) (split xs) := by
  intro vs hv
  obtain ⟨us,hu,hw⟩ := List.mem_flatMap.mp hv
  rcases List.mem_cons.mp hw with e|e
  · rw [e]; exact center_chain (h us hu)
  obtain ⟨u,he,rfl⟩ := List.mem_map.mp e
  exact row_chain ((h us hu).2 u he) false

end CFMPA.Quant.Rows
