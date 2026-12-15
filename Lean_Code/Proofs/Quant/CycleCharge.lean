import Lean_Code.Proofs.Quant.CycleKind

noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset Style
variable {D : Size}



def coeff (D : Size) (n : ℕ) (x y : X D n) :=
  (if (p D n).same x y then (style D n x).diag else 0) +
  ∑ u, if (p D n).near x y u then off (style D n x) (style D n y) else 0

def due (D : Size) (n : ℕ) (x y : (p D n).Ticket) :=
  coeff D (n+1) x y + (if x.role = false ∧ (p D (n+1)).same x y then 1 else 0)

def charge (D : Size) (n : ℕ) (x y : X D n) (r s : Bool) (i j : ℕ) :=
  (if (p D n).same x y then (style D n x).onRow r s i j else 0) +
  ∑ u, if (p D n).near x y u then (style D n x).across (style D n y) u r s i j else 0

def direct (D : Size) (n : ℕ) (x y : (p D n).Ticket) :=
  (if (p D n).same x.parent y.parent ∧ x.role=y.role ∧ x.slot=y.slot then
    (style D (n+1) x).diag + (if x.role then 0 else 1) else 0)

def indirect (D : Size) (n : ℕ) (x y : (p D n).Ticket) (u : Bool) :=
  if (p D n).near x.parent y.parent u ∧ x.role = false ∧ y.role = false ∧
    x.slot = tip ((p D n).last x.parent) u ∧ y.slot = tip ((p D n).last y.parent) (!u)
  then (middle true).diag + 1 else 0

def directEdge (D : Size) (n : ℕ) (x y : (p D n).Ticket) (u : Bool) :=
  if (p D n).same x.parent y.parent ∧ x.role=y.role ∧ StepTo x.slot y.slot u then
    off (style D (n+1) x) (style D (n+1) y) else 0

def indirectEdge (D : Size) (n : ℕ) (x y : (p D n).Ticket) (u : Bool) :=
  if (p D n).crossing x y u ∨ (p D n).crossing y x (!u)
  then off (middle true) (middle false) else 0

theorem coeff_nonneg (n) (x y : X D n) : 0 ≤ coeff D n x y := by
  unfold coeff Style.diag off
  apply add_nonneg
  · split <;> positivity
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem charges_nonneg (n) (x y : X D n) (r s i j) : 0 ≤ charge D n x y r s i j := by
  simp only [charge,onRow,across,Style.diag,off]
  apply add_nonneg
  · split_ifs <;> positivity
  exact sum_nonneg fun _ _ => by split_ifs <;> positivity

variable {n : ℕ} (x y : (p D n).Ticket)

theorem due_diag :
    (if (p D (n+1)).same x y then (style D (n+1) x).diag else 0) +
    (if x.role = false ∧ (p D (n+1)).same x y then 1 else 0) ≤
    direct D n x y + ∑ u, indirect D n x y u := by
  have hd : 0 ≤ direct D n x y := by simp only [direct,Style.diag]; split_ifs <;> positivity
  have hi (u) : 0 ≤ indirect D n x y u := by simp only [indirect,Style.diag]; split <;> positivity
  by_cases he : (p D (n+1)).same x y
  · rw [if_pos he]
    simp only [he,and_true]
    change (p D n).equivalent x y at he
    rcases he with h|⟨hx,hy,u,v,ha,hb,rfl,_,_,hn⟩
    · rw [direct,if_pos h]
      have := sum_nonneg (s := univ) (fun u _ => hi u)
      cases x.role <;> simp <;> linarith [hi true,hi false]
    have hs := apex_style (x := x) (y := y) hx hn ha
    rw [hs,hx,if_pos rfl]
    have hu := single_le_sum (f := indirect D n x y) (fun u _ => hi u) (mem_univ u)
    rw [indirect,if_pos ⟨hn,hx,hy,ha,hb⟩] at hu
    linarith
  simp only [he,and_false,↓reduceIte,add_zero]
  exact add_nonneg hd (sum_nonneg (fun u _ => hi u))

theorem due_edge (u) :
    (if (p D (n+1)).near x y u then off (style D (n+1) x) (style D (n+1) y) else 0) ≤
      directEdge D n x y u + indirectEdge D n x y u := by
  have hd : 0 ≤ directEdge D n x y u := by simp only [directEdge,off]; split <;> positivity
  have hi : 0 ≤ indirectEdge D n x y u := by simp only [indirectEdge,off]; split <;> positivity
  split
  next h =>
    rcases Program.origin (stable D n) h with ha|hb|hc
    · rw [directEdge,if_pos ha]
      exact le_add_of_nonneg_right hi
    · obtain ⟨l,r⟩ := crossing_style hb h
      rw [l,r,indirectEdge,if_pos (Or.inl hb)]
      exact le_add_of_nonneg_left hd
    · obtain ⟨r,l⟩ := crossing_style hc ((stable D (n+1)).swap h)
      rw [l,r,indirectEdge,if_pos (Or.inr hc)]
      exact le_add_of_nonneg_left hd
  exact add_nonneg hd hi



variable {n : ℕ} (x y : (p D n).Ticket)

theorem direct_charge :
    direct D n x y + ∑ u, directEdge D n x y u =
      if (p D n).same x.parent y.parent then
        (style D n x.parent).onRow x.role y.role x.slot y.slot else 0 := by
  by_cases he : (p D n).same x.parent y.parent
  · have hs := (labeled D n).equal he
    by_cases hr : x.role = y.role
    · simp only [hr,direct,directEdge,onRow,he,true_and,↓reduceIte,Fintype.sum_bool,StepTo,
      Bool.false_eq_true,spawned,hs]
      split_ifs <;> first | omega | ring
    simp [direct,directEdge,hr,onRow]
  simp [direct,directEdge,he]

theorem indirect_charge (u : Bool) :
    indirect D n x y u + indirectEdge D n x y u =
      if (p D n).near x.parent y.parent u then
        (style D n x.parent).across (style D n y.parent) u x.role y.role x.slot y.slot else 0 := by
  have hn : (p D n).near y.parent x.parent (!u) ↔ (p D n).near x.parent y.parent u :=
    ⟨fun h => by simpa using (stable D n).swap h,fun h => (stable D n).swap h⟩
  simp only [indirect,indirectEdge,Program.crossing,hn,Bool.not_not,across,← (aligned D n _).1]
  by_cases he : (p D n).near x.parent y.parent u
  · cases hr : x.role <;> cases hs : y.role <;> simp [he,and_comm]
  simp [he]

theorem due_le_charge :
    due D n x y ≤ charge D n x.parent y.parent x.role y.role x.slot y.slot := by
  have h := sum_le_sum (s := univ) (fun u _ => due_edge x y u)
  rw [sum_add_distrib] at h
  have e := sum_congr (s₁ := univ) rfl (fun u _ => indirect_charge x y u)
  rw [sum_add_distrib] at e
  unfold due coeff charge
  linarith only [due_diag x y,h,e,direct_charge x y]


end CFMPA.Quant.Physical.Cycle
