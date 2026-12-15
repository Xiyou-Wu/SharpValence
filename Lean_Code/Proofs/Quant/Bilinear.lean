import Lean_Code.Proofs.Quant.Row

/-! R2 Lemma 5.3. The list algorithm really adds the two neighboring
apex entries and keeps both leaf copies. No hypothesis on the coefficients
of the expanded child form is used. -/
noncomputable section
namespace CFMPA.Quant.Rows
open Kind

def Row.join (r : Row) : List Spoke → List Spoke
  | [] => r.all
  | x :: xs => r.a :: r.b :: (r.mid.toList ++ merge r.d x :: xs)

def centerChild : List Spoke → List Spoke
  | [] => []
  | u :: us => (row u true).join (centerChild us)

def leaf (u : Spoke) := (row u false).all

def children (us : List Spoke) := centerChild us :: us.map leaf

def leavesE (us : List Spoke) := (us.map fun u => E false (leaf u)).sum

def total (xs : List (List Spoke)) := (xs.map (E false)).sum

def dot (xs : List Spoke) := (xs.map fun u => u.x * u.y).sum

theorem E_center (xs : List Spoke) : E true xs = E false xs + dot xs := by
  induction xs with
  | nil => simp [E,dot]
  | cons u us ih =>
    simp only [E,ih,Dq,dot,List.map_cons,List.sum_cons]
    simp
    ring

theorem two_first (u : Spoke) (us : List Spoke) :
    ∃ ys, centerChild (u :: us) = (row u true).a :: (row u true).b :: ys := by
  rw [centerChild]
  cases centerChild us <;> exact ⟨_,rfl⟩

theorem join_cost (u v : Spoke) (vs : List Spoke) :
    E true (centerChild (u :: v :: vs)) = E true (row u true).all +
      E true (centerChild (v :: vs)) + delta u v := by
  obtain ⟨ys,e⟩ := two_first v vs
  rw [centerChild,e]
  unfold delta
  cases h : (row u true).mid <;> simp [Row.join,Row.all,Row.previous,h,E,next] <;> ring

def Good (us : List Spoke) := us.IsChain Adj ∧ ∀ u ∈ us, u.ok

theorem energy_step (us : List Spoke) (h : Good us) :
    E true (centerChild us) + leavesE us ≤ E false us := by
  induction us with
  | nil => simp [centerChild,leavesE,E]
  | cons u us ih =>
    have hu := h.2 u (by simp)
    have hcost : E true (row u true).all + E false (leaf u) ≤ Dq false u := cost_le u hu
    cases us with
    | nil =>
      simp only [centerChild,Row.join,leavesE,E,next,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,add_zero]
      exact hcost
    | cons v vs =>
      obtain ⟨hadj,hchain⟩ := List.isChain_cons_cons.mp h.1
      have hh := ih ⟨hchain,fun w hw => h.2 w (List.mem_cons_of_mem u hw)⟩
      have hd := delta_le u v hadj hu (h.2 v (by simp))
      have step : leavesE (u :: v :: vs) = E false (leaf u) + leavesE (v :: vs) := by
        simp [leavesE]
      rw [join_cost,step,E,next]
      linarith only [hh,hd,hcost]

theorem bilinear (us : List Spoke) (h : Good us) :
    total (children us) + dot (centerChild us) ≤ E false us := by
  have he := energy_step us h
  rw [E_center] at he
  simp only [total,children,List.map_cons,List.map_map,List.sum_cons]
  change E false (centerChild us) + leavesE us + _ ≤ _
  linarith

def split (xs : List (List Spoke)) := xs.flatMap children
def throughput (xs : List (List Spoke)) := (xs.map fun us => dot (centerChild us)).sum

theorem family_bilinear (xs : List (List Spoke)) (h : ∀ us ∈ xs, Good us) :
    total (split xs) + throughput xs ≤ total xs := by
  induction xs with
  | nil => simp [total,split,throughput]
  | cons us xs ih =>
    have h₁ := bilinear us (h us (by simp))
    have h₂ := ih (fun vs hv => h vs (List.mem_cons_of_mem us hv))
    have ts : total (split (us :: xs)) = total (children us) + total (split xs) := by
      simp [split,total]
    rw [ts]
    simp only [throughput,List.map_cons,List.sum_cons] at *
    rw [show total (us :: xs) = E false us + total xs by simp [total]]
    linarith only [h₁,h₂]

end CFMPA.Quant.Rows
