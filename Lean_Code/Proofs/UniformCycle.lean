import Lean_Code.Proofs.Cyclic
/-! R2 L1889–1902. The uniform cyclic star and all its descendants. -/
noncomputable section
namespace CFMPA.Quant.Rows.Loop
open Kind Filter

def unit (d : ℕ) : Spoke := ⟨I,1/d,1/d,false⟩
def wheel (d : ℕ) : Loop := ⟨unit d,List.replicate (d-2) (unit d),unit d⟩

theorem wheel_list {d : ℕ} (h : 2 ≤ d) : (wheel d).list = List.replicate d (unit d) := by
  let u := unit d
  have he (n : ℕ) : List.replicate n u ++ [u] = List.replicate (n+1) u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,ih,← List.replicate_succ]
  change u :: (List.replicate (d-2) u ++ [u]) = _
  rw [he,← List.replicate_succ,show d-2+1+1 = d by omega]

theorem wheel_valid {d : ℕ} (h : 2 ≤ d) : (wheel d).valid (1/d) := by
  have he : Adj (unit d) (unit d) := by simp [Adj,Inside,unit]
  refine ⟨?_,he⟩
  rw [wheel_list h]
  have hi (n : ℕ) : (List.replicate n (unit d)).IsChain Adj := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ]
      cases n with
      | zero => simp
      | succ n => rw [List.replicate_succ] at ih ⊢;exact List.isChain_cons_cons.mpr ⟨he,ih⟩
  refine ⟨hi _,fun u hu => ?_⟩
  have hu' := (List.mem_replicate.mp hu).2
  subst u
  simp [Bounded,Spoke.ok,unit]

theorem wheel_energy {d : ℕ} (h : 2 ≤ d) : (wheel d).energy = 1.028/d := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let u := unit d
  have H (n : ℕ) : E false (List.replicate (n+1) u) + Cq u u =
      ((n:ℝ)+1) * (Dq false u + Cq u u) := by
    induction n with
    | zero => simp [E,next]
    | succ n ih =>
      rw [List.replicate_succ,E]
      have hv : next u (List.replicate (n+1) u) = Cq u u := by rw [List.replicate_succ];rfl
      rw [hv,Nat.cast_succ];linarith
  rw [energy,wheel_list h]
  have he := H (d-1)
  rw [show d-1+1=d by omega, Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,sub_add_cancel] at he
  change E false (List.replicate d u) + Cq u u = _
  rw [he]
  norm_num [Dq,Cq,pairKind,D,C,u,unit]
  field_simp
  <;> ring

def middle (d : ℕ) := (row (unit d) true).b
def joint (d : ℕ) := (wheel d).seam
def arc (d : ℕ) : ℕ → List Spoke
  | 0 => []
  | n+1 => middle d :: middle d :: joint d :: arc d n

theorem center_uniform (d n : ℕ) :
    centerChild (List.replicate (n+1) (unit d)) =
      (row (unit d) true).a :: (arc d n ++ [middle d,middle d,(row (unit d) true).d]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,centerChild,ih];rfl

theorem closed_uniform {d : ℕ} (h : 2 ≤ d) :
    (wheel d).nextLoop.list = joint d :: (arc d (d-1) ++ [middle d,middle d]) := by
  rw [close_list,wheel_list h]
  have e := center_uniform d (d-1)
  rw [show d-1+1=d by omega] at e
  rw [e,List.tail_cons,List.dropLast_append_of_ne_nil (by simp)]
  rfl

theorem initial {d : ℕ} (h : 2 ≤ d) :
    (wheel d).nextLoop.valid (0.34/d) ∧ Valid (0.34/d) ((wheel d).list.map leaf) := by
  have hu := advance _ (wheel_valid h)
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm : Bounded (0.34/d) (middle d) := by
    norm_num [Bounded,Spoke.ok,middle,unit,row,Spoke.share]
    all_goals repeat' constructor
    all_goals first | positivity | field_simp <;> norm_num
  have hj : Bounded (0.34/d) (joint d) := by
    norm_num [Bounded,Spoke.ok,joint,wheel,seam,unit,row,Spoke.share,merge]
    all_goals repeat' constructor
    all_goals first | positivity | field_simp <;> norm_num
  have ha (n : ℕ) : ∀ u ∈ arc d n, Bounded (0.34/d) u := by
    induction n with
    | zero => simp [arc]
    | succ n ih => simp only [arc,List.forall_mem_cons];exact ⟨hm,hm,hj,ih⟩
  refine ⟨⟨⟨hu.1.1,?_⟩,hu.2⟩,?_⟩
  · rw [closed_uniform h]
    simp only [List.forall_mem_cons,List.forall_mem_append]
    exact ⟨hj,ha _,hm,hm,by simp⟩
  intro l hl
  obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hl
  rw [wheel_list h] at hu'
  rw [(List.mem_replicate.mp hu').2]
  norm_num [Chain,leaf,Row.all,row,unit,Spoke.share,Adj,Inside,Bounded,Spoke.ok]
  all_goals repeat' constructor
  all_goals first | positivity | field_simp <;> norm_num

theorem all_uniform {d : ℕ} (h : 2 ≤ d) :
    Summable (bill (wheel d) []) ∧ (∑' n, bill (wheel d) [] n) ≤ 1.028/d ∧
    ∀ n, let q := stage (wheel d) [] (n+1)
         q.1.valid (0.34/d * 0.46^n) ∧ Valid (0.34/d * 0.46^n) q.2 := by
  obtain ⟨hs,hb,_⟩ := cumulative (wheel_valid h) (xs := []) (by simp [Valid])
  refine ⟨hs,by simpa [wheel_energy h,total] using hb,fun n => ?_⟩
  have he : stage (wheel d) [] (n+1) =
      stage (wheel d).nextLoop ((wheel d).list.map leaf) n := by
    induction n with
    | zero => simp [stage,split]
    | succ n ih => rw [stage,ih];rfl
  rw [he]
  exact stage_valid (initial h).1 (initial h).2 n
end CFMPA.Quant.Rows.Loop
