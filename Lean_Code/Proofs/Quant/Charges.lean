import Lean_Code.Proofs.Quant.Origin

/-! R2 Lemma 5.3. Physical-ticket potential, including both copies of a
shared apex. A diagonal and both neighboring terms are charged separately. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical

def coeff (n : ℕ) (x y : X n) :=
  (if (p n).same x y then (style n x).diag else 0) +
  ∑ u, if (p n).near x y u then off (style n x) (style n y) else 0

def due (n : ℕ) (x y : (p n).Ticket) :=
  coeff (n+1) x y + (if x.role = false ∧ (p (n+1)).same x y then 1 else 0)

def charge (n : ℕ) (x y : X n) (r s : Bool) (i j : ℕ) :=
  (if (p n).same x y then (style n x).onRow r s i j else 0) +
  ∑ u, if (p n).near x y u then (style n x).across (style n y) u r s i j else 0

def direct (n : ℕ) (x y : (p n).Ticket) :=
  (if (p n).same x.parent y.parent ∧ x.role=y.role ∧ x.slot=y.slot then
    (style (n+1) x).diag + (if x.role then 0 else 1) else 0)

def indirect (n : ℕ) (x y : (p n).Ticket) (u : Bool) :=
  if (p n).near x.parent y.parent u ∧ x.role = false ∧ y.role = false ∧
    x.slot = tip ((p n).last x.parent) u ∧ y.slot = tip ((p n).last y.parent) (!u)
  then (middle true).diag + 1 else 0

def directEdge (n : ℕ) (x y : (p n).Ticket) (u : Bool) :=
  if (p n).same x.parent y.parent ∧ x.role=y.role ∧ StepTo x.slot y.slot u then
    off (style (n+1) x) (style (n+1) y) else 0

def indirectEdge (n : ℕ) (x y : (p n).Ticket) (u : Bool) :=
  if (p n).crossing x y u ∨ (p n).crossing y x (!u)
  then off (middle true) (middle false) else 0

theorem coeff_nonneg (n) (x y : X n) : 0 ≤ coeff n x y := by
  unfold coeff Style.diag off
  apply add_nonneg
  · split <;> positivity
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem charges_nonneg (n) (x y : X n) (r s i j) : 0 ≤ charge n x y r s i j := by
  simp only [charge,onRow,across,Style.diag,off]
  apply add_nonneg
  · split_ifs <;> positivity
  exact sum_nonneg fun _ _ => by split_ifs <;> positivity

variable {n : ℕ} (x y : (p n).Ticket)

theorem due_diag :
    (if (p (n+1)).same x y then (style (n+1) x).diag else 0) +
    (if x.role = false ∧ (p (n+1)).same x y then 1 else 0) ≤
    direct n x y + ∑ u, indirect n x y u := by
  have hd : 0 ≤ direct n x y := by simp only [direct,Style.diag]; split_ifs <;> positivity
  have hi (u) : 0 ≤ indirect n x y u := by simp only [indirect,Style.diag]; split <;> positivity
  by_cases he : (p (n+1)).same x y
  · rw [if_pos he]
    simp only [he,and_true]
    change (p n).equivalent x y at he
    rcases he with h|⟨hx,hy,u,v,ha,hb,rfl,_,_,hn⟩
    · rw [direct,if_pos h]
      have := sum_nonneg (s := univ) (fun u _ => hi u)
      cases x.role <;> simp <;> linarith [hi true,hi false]
    have hs := apex_style (x := x) (y := y) hx hn ha
    rw [hs,hx,if_pos rfl]
    have hu := single_le_sum (f := indirect n x y) (fun u _ => hi u) (mem_univ u)
    rw [indirect,if_pos ⟨hn,hx,hy,ha,hb⟩] at hu
    linarith
  simp only [he,and_false,↓reduceIte,add_zero]
  exact add_nonneg hd (sum_nonneg (fun u _ => hi u))

theorem due_edge (u) :
    (if (p (n+1)).near x y u then off (style (n+1) x) (style (n+1) y) else 0) ≤
      directEdge n x y u + indirectEdge n x y u := by
  have hd : 0 ≤ directEdge n x y u := by simp only [directEdge,off]; split <;> positivity
  have hi : 0 ≤ indirectEdge n x y u := by simp only [indirectEdge,off]; split <;> positivity
  split
  next h =>
    rcases Program.origin (stable n) h with ha|hb|hc
    · rw [directEdge,if_pos ha]
      exact le_add_of_nonneg_right hi
    · obtain ⟨l,r⟩ := crossing_style hb h
      rw [l,r,indirectEdge,if_pos (Or.inl hb)]
      exact le_add_of_nonneg_left hd
    · obtain ⟨r,l⟩ := crossing_style hc ((stable (n+1)).swap h)
      rw [l,r,indirectEdge,if_pos (Or.inr hc)]
      exact le_add_of_nonneg_left hd
  exact add_nonneg hd hi

end CFMPA.Quant.Physical
