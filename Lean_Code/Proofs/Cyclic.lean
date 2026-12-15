import Lean_Code.Proofs.Quant.Iterations

/-! R2 L925. Close an ordinary list by identifying its two endpoint
apex entries and adding the missing last-first cross term. -/
noncomputable section
namespace CFMPA.Quant.Rows
open Kind Filter
open scoped Topology

structure Loop where
  head : Spoke
  body : List Spoke
  tail : Spoke

namespace Loop
def list (p : Loop) := p.head :: (p.body ++ [p.tail])
def valid (p : Loop) (m : ℝ) := Chain m p.list ∧ Adj p.tail p.head
def energy (p : Loop) := E false p.list + Cq p.tail p.head
def seam (p : Loop) := merge (row p.tail true).d (row p.head true).a

private theorem cut (a b : Spoke) (us : List Spoke) :
    ∃ ys, centerChild (a :: (us ++ [b])) =
      (row a true).a :: (row a true).b ::
        (ys ++ [(row b true).previous,(row b true).d]) := by
  induction us generalizing a with
  | nil =>
    refine ⟨(row a true).mid.toList ++ [merge (row a true).d (row b true).a] ++ ((row b true).mid.toList.map fun _ => (row b true).b),?_⟩
    cases e : (row b true).mid <;>
      simp [centerChild, Row.join,Row.all,e,Row.previous]
  | cons c us ih =>
    obtain ⟨ys,e⟩ := ih c
    refine ⟨(row a true).mid.toList ++ merge (row a true).d (row c true).a ::
      (row c true).b :: ys,?_⟩
    rw [List.cons_append,centerChild,e,Row.join]
    simp

def nextLoop (p : Loop) : Loop :=
  ⟨p.seam,(row p.head true).b :: (cut p.head p.tail p.body).choose,
    (row p.tail true).previous⟩

private theorem end_cost (us : List Spoke) (c d : Spoke) :
    E true (us ++ [c,d]) = E true (us ++ [c]) + Cq c d + Dq true d := by
  induction us with
  | nil => simp [E,next]
  | cons u us ih =>
    rw [List.cons_append,List.cons_append,E,E,ih]
    have hn : next u (us ++ [c,d]) = next u (us ++ [c]) := by cases us <;> rfl
    rw [hn]
    ring

private theorem energy_close (p : Loop) :
    p.nextLoop.energy + dot p.nextLoop.list =
      E true (centerChild p.list) + delta p.tail p.head := by
  rw [energy,add_right_comm,← E_center]
  unfold list
  rw [(cut p.head p.tail p.body).choose_spec]
  try dsimp only [nextLoop,List.cons_append]
  conv_lhs => lhs; rw [E,next]
  conv_rhs => lhs; rw [E,next]
  have he := end_cost ((row p.head true).b :: (cut p.head p.tail p.body).choose) (row p.tail true).previous (row p.tail true).d
  simp only [List.cons_append] at he
  rw [he]
  unfold seam delta
  try dsimp only [nextLoop,List.cons_append]
  ring

theorem estimate (p : Loop) {m : ℝ} (h : p.valid m) :
    p.nextLoop.energy + leavesE p.list + dot p.nextLoop.list ≤ p.energy := by
  have H := energy_step p.list h.1.good
  have K := delta_le _ _ h.2 (h.1.good.2 _ (by simp [list])) (h.1.good.2 _ (by simp [list]))
  rw [add_right_comm,energy_close,energy]
  linarith

private theorem prefix_chain (m : ℝ) (us : List Spoke) (c : Spoke)
    (h : Chain m (us ++ [c])) : Chain m us :=
  ⟨h.1.prefix (List.prefix_append _ _),fun u hu => h.2 u (by simp [hu])⟩

theorem advance (p : Loop) {m : ℝ} (h : p.valid m) :
    p.nextLoop.valid (0.46*m) := by
  have H := center_chain h.1
  unfold list at H
  rw [(cut p.head p.tail p.body).choose_spec] at H
  have H' := prefix_chain (0.46*m) ((row p.head true).b ::
    ((cut p.head p.tail p.body).choose ++ [(row p.tail true).previous])) (row p.tail true).d
  simp only [List.cons_append,List.append_assoc] at H'
  have K := H' ⟨(List.isChain_cons_cons.mp H.1).2,
    fun u hu => H.2 u (List.mem_cons_of_mem _ hu)⟩
  have hs : Bounded (0.46*m) p.seam :=
    merge_bound (h.1.2 _ (by simp [list])) (h.1.2 _ (by simp [list])) h.2
  have hb (u : Spoke) : (row u true).b.k = I ∧ (row u true).previous.k = I := by
    obtain ⟨k,x,y,l⟩ := u
    cases k <;> cases l <;> exact ⟨rfl,rfl⟩
  refine ⟨⟨List.isChain_cons_cons.mpr ⟨?_,K.1⟩,?_⟩,?_⟩
  · exact ⟨Or.inr (hb p.head).1,Or.inl (Or.inr rfl),Or.inl (Or.inl (hb p.head).1)⟩
  · exact List.forall_mem_cons.mpr ⟨hs,K.2⟩
  · exact ⟨Or.inl (hb p.tail).2,Or.inl (Or.inl (hb p.tail).2),Or.inl (Or.inr rfl)⟩

def stage (p : Loop) (xs : List (List Spoke)) : ℕ → Loop × List (List Spoke)
  | 0 => (p,xs)
  | n+1 =>
    let q := stage p xs n
    (q.1.nextLoop,q.1.list.map leaf ++ split q.2)

variable {p : Loop} {xs : List (List Spoke)} {m : ℝ}

theorem stage_valid (h : p.valid m) (g : Valid m xs) (n : ℕ) :
    (stage p xs n).1.valid (m*0.46^n) ∧ Valid (m*0.46^n) (stage p xs n).2 := by
  induction n with
  | zero => simp [stage,h,g]
  | succ n ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ (0.46 : ℝ),stage]
    refine ⟨advance _ ih.1,fun v hv => ?_⟩
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact row_chain (ih.1.1.2 u hu) false
    exact next_valid ih.2 v hv

def bill (p : Loop) (xs : List (List Spoke)) (n : ℕ) :=
  let q := stage p xs n
  dot q.1.nextLoop.list + throughput q.2

theorem cumulative (h : p.valid m) (g : Valid m xs) :
    Summable (bill p xs) ∧ (∑' n, bill p xs n) ≤ p.energy + total xs ∧
      Tendsto (bill p xs) atTop (𝓝 0) := by
  let f (n) := (stage p xs n).1.energy + total (stage p xs n).2
  apply infinite_energy (E := f)
  · intro n
    obtain ⟨hv,hw⟩ := stage_valid h g n
    let q := stage p xs n
    have H := q.1.estimate hv
    have K := family_bilinear q.2 fun u hu => (hw u hu).good
    have e : total (q.1.list.map leaf ++ split q.2) = leavesE q.1.list + total (split q.2) := by
      simp [total,leavesE,Function.comp_def]
    change q.1.nextLoop.energy + total (q.1.list.map leaf ++ split q.2) +
      (dot q.1.nextLoop.list + throughput q.2) ≤ q.1.energy + total q.2
    rw [e]
    linarith only [H,K]
  · intro n
    obtain ⟨hv,hw⟩ := stage_valid h g n
    let q := (stage p xs n).1
    have hh := hv.1.good.2 q.head (by simp [q,list])
    have ht := hv.1.good.2 q.tail (by simp [q,list])
    have hc : 0 ≤ Cq q.tail q.head := by
      obtain ⟨h₁,h₂⟩ := hh
      obtain ⟨h₃,h₄⟩ := ht
      unfold Cq
      positivity
    refine add_nonneg (add_nonneg (energy_nonneg _ hv.1.good.2) hc) ?_
    apply List.sum_nonneg
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact energy_nonneg _ (hw u hu).good.2
  · intro n
    obtain ⟨hv,hw⟩ := stage_valid h g n
    refine add_nonneg (dot_nonneg (advance _ hv).1.good) ?_
    apply List.sum_nonneg
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact dot_nonneg (center_chain (hw u hu)).good

end Loop
end CFMPA.Quant.Rows

namespace CFMPA.Quant.Rows.Loop
theorem close_list (p : Loop) :
    p.nextLoop.list = p.seam :: ((centerChild p.list).tail.dropLast) := by
  unfold list
  rw [(cut p.head p.tail p.body).choose_spec]
  have he (us : List Spoke) (x y : Spoke) : (us ++ [x,y]).dropLast = us ++ [x] := by
    rw [show us ++ [x,y] = (us ++ [x]) ++ [y] by simp]; simp only [List.dropLast_append_of_ne_nil (by simp : [y] ≠ [])]; simp
  simp only [List.tail_cons,List.dropLast_cons_of_ne_nil (by simp : (cut p.head p.tail p.body).choose ++ [(row p.tail true).previous,(row p.tail true).d] ≠ []),he,nextLoop,List.cons_append]
end CFMPA.Quant.Rows.Loop
