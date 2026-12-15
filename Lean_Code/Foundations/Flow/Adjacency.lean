import Lean_Code.Foundations.Flow.Local
import Lean_Code.Foundations.Combinatorics.Layer

/-! R1 313–329, 341–379. The two sides of a private successor
    are read from adjacent positions on the same chain. -/
namespace CFMP7.Flow
open CFMP7.Combinatorics.Layer Side Row
noncomputable section

instance privateDecider (n i : ℕ) : Decidable (IsPrivate n i) := by
  unfold IsPrivate
  infer_instance

def sectors (n i : ℕ) : ℕ := if IsPrivate n i then 2 else 3

theorem face_pair {n : ℕ} (h : 1 ≤ n) (i : Fin (n+1)) :
    (sectors n i.val, sectors n (i.val+1)) = (2,2) ∨
    (sectors n i.val, sectors n (i.val+1)) = (2,3) ∨
    (sectors n i.val, sectors n (i.val+1)) = (3,2) := by
  have := segment h i
  unfold sectors
  split_ifs <;> simp_all

theorem chosen_pair {d : ℕ} (h : 7 ≤ d) :
    let n := privateCount d 2
    1 ≠ n ∧ sectors n 0 = 3 ∧ sectors n 2 = 2 ∧
    sectors n (n-1) = 2 ∧ sectors n (n+1) = 3 := by
  obtain ⟨hne,_,a,b,_⟩ := twoNearest h
  refine ⟨hne,?_,if_pos a,if_pos b,?_⟩ <;> simp [sectors, IsPrivate]

/-- At the two ends of an active XY, flags denote the activity of XZ
    and YZ, regardless of the actual amount they pay to the face tip. -/
def partner (active : Bool) : Side := if active then M else S

def tipMode (x y : Bool) : Attach :=
  if x then .left else if y then .right else .neither

theorem tip_ends {x y : Bool} (one : ¬ (x = true ∧ y = true)) :
    ends (tipMode x y) = (partner x, partner y) := by
  cases x <;> cases y <;> simp_all [ends, partner, tipMode]

/-- Only replacement at XZ can create the spoke X–P' where P' is a
    private point of XZ. A chain segment cannot be a spoke. -/
inductive Spoke {V E F : Type} (n : E → ℕ) (active : E → Prop)
    (x : V) : Vert V F n → Vert V F n → Prop
  | viaTip (f : F) : Spoke n active x (old n x) (tip n f)
  | viaPrivate (e : E) (i : Fin (n e)) (h : active e) :
      Spoke n active x (old n x) (pt n e i)

theorem s_exposed {V E F : Type} {n : E → ℕ} {active : E → Prop} (x : V)
    (f : F) (e : E) (i : Fin (n e)) (b : Bool) (hb : b = true ↔ active e)
    (hs : partner b = S) :
    ¬ Spoke (F := F) n active x (old n x) (pt n e i) ∧
    ¬ Spoke n active x (tip n f) (pt n e i) := by
  have h : ¬ active e := by
    intro ha
    simp [partner, hb.mpr ha] at hs
  constructor
  · intro hm
    cases hm with
    | viaPrivate _ _ he => exact h he
  · intro hm
    cases hm

theorem j2_fan (a b : Side) (w : ℝ) (k : Fin 4) (hk : k = 0 ∨ k = 1)
    (x y : Bool) (one : ¬ (x = true ∧ y = true)) :
    let z : Inlet := ((two a b,w),k)
    Fan [z] [(two N (partner x), value z), (two N (partner y), value z)] (value z) := by
  intro z
  have hc : privateCost (.j2 (tipMode x y)) ≤ factor z := by
    rcases hk with rfl | rfl <;> exact le_rfl
  simpa only [firstRow, secondRow, sides, tip_ends one] using Fan.priv z _ hc

theorem j3_fan (t : Row) (w : ℝ) (ht : t = merge ∨ t = waist)
    (x y u v : Bool) (one : ¬ (x = true ∧ y = true)) (two' : ¬ (u = true ∧ v = true)) :
    let z : Inlet := ((t,w),0)
    Fan [z] [(two (partner x) (partner u), value z),
      (two (partner y) (partner v), value z)] (value z) := by
  intro z
  have hc : privateCost (.j3 (tipMode x y) (tipMode u v)) ≤ factor z := by
    rcases ht with rfl | rfl <;> exact le_rfl
  simpa only [firstRow, secondRow, sides, tip_ends one, tip_ends two'] using Fan.priv z _ hc

theorem s_fan (w : ℝ) (x y : Bool) (one : ¬ (x = true ∧ y = true)) :
    let z : Inlet := ((single,w),0)
    Fan [z] [(two S (partner x), value z), (two S (partner y), value z)] (value z) := by
  intro z
  have hc : privateCost (.j3single (tipMode x y)) ≤ factor z := le_rfl
  simpa only [firstRow, secondRow, sides, tip_ends one] using Fan.priv z _ hc

end
end CFMP7.Flow
