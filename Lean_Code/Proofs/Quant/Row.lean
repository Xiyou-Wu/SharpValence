import Lean_Code.Proofs.Quant.Split

/-! R2 §5. A row is the actual list of three or four shares, before
merging. Both (real) input mass vectors are carried together; the orientation
bit distinguishes the two end positions. -/
noncomputable section
namespace CFMPA.Quant.Rows
open Kind

structure Spoke where
  k : Kind
  x : ℝ
  y : ℝ
  left : Bool

structure Row where
  a : Spoke
  b : Spoke
  mid : Option Spoke
  d : Spoke

def Spoke.ok (u : Spoke) := 0 ≤ u.x ∧ 0 ≤ u.y

def Spoke.share (u : Spoke) (k : Kind) (r : ℝ) (left : Bool := true) : Spoke :=
  ⟨k,r*u.x/100,r*u.y/100,left⟩

def row (u : Spoke) (center : Bool) : Row :=
  let v := if center then J else K
  let w := if center then M else N
  match u.k with
  | I => ⟨u.share v 16,u.share I 34,some (u.share I 34),u.share v 16 false⟩
  | J => ⟨u.share v 27,u.share I 46,none,u.share v 27 false⟩
  | K => if u.left then ⟨u.share K 37,u.share I 43,none,u.share v 20 false⟩
         else ⟨u.share v 20,u.share I 43,none,u.share K 37 false⟩
  | M => if u.left then ⟨u.share w 39,u.share I 39,none,u.share v 22 false⟩
         else ⟨u.share v 22,u.share I 39,none,u.share w 39 false⟩
  | N => if u.left then ⟨u.share K 26,u.share I 30,some (u.share I 30),u.share v 14 false⟩
         else ⟨u.share v 14,u.share I 30,some (u.share I 30),u.share K 26 false⟩

def Row.all (r : Row) := r.a :: r.b :: (r.mid.toList ++ [r.d])
def Row.previous (r : Row) := r.mid.getD r.b
def merge (u v : Spoke) : Spoke := ⟨J,u.x+v.x,u.y+v.y,true⟩

def Dq (b : Bool) (u : Spoke) :=
  ((D u.k : ℝ) / 10000 + if b then 1 else 0)*u.x*u.y

def pairKind (u v : Spoke) := if u.k = I then v.k else u.k

def Cq (u v : Spoke) :=
  (C (pairKind u v) : ℝ)/10000*(u.x*v.y+v.x*u.y)

def next (u : Spoke) : List Spoke → ℝ
  | [] => 0
  | v :: _ => Cq u v

def E (b : Bool) : List Spoke → ℝ
  | [] => 0
  | u :: us => Dq b u + next u us + E b us

def cost (u : Spoke) := E true (row u true).all + E false (row u false).all

theorem row_cost (u : Spoke) :
    cost u = (A u.k : ℝ)/10^8*(u.x*u.y) := by
  obtain ⟨k,x,y,b⟩ := u
  cases k <;> cases b <;>
    norm_num [show J ≠ I by decide,show K ≠ I by decide,show M ≠ I by decide,show N ≠ I by decide,cost,row,Row.all,Spoke.share,E,next,Dq,Cq,pairKind,A,shares,U,V,W,P,R,C,D] <;> ring

theorem cost_le (u : Spoke) (hu : u.ok) : cost u ≤ Dq false u := by
  have h : (A u.k : ℝ) ≤ 10000 * D u.k := by exact_mod_cast (Nat.le.intro (margins u.k).1)
  rw [row_cost]
  simp only [Dq,Bool.false_eq_true,↓reduceIte,add_zero]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hu.1 hu.2)]

def delta (u v : Spoke) : ℝ :=
  let r := row u true
  let s := row v true
  Dq true (merge r.d s.a) - Dq true r.d - Dq true s.a +
    Cq r.previous (merge r.d s.a) - Cq r.previous r.d +
    Cq (merge r.d s.a) s.b - Cq s.a s.b

def Inside (u : Spoke) := u.k = I ∨ u.k = J

def Adj (u v : Spoke) : Prop :=
  (u.k = I ∨ v.k = I) ∧ (Inside u ∨ u.left = true) ∧ (Inside v ∨ v.left = false)

set_option maxHeartbeats 1000000 in
theorem delta_cost (u v : Spoke) (h : Adj u v) :
    delta u v = (B (pairKind u v) : ℝ)/10^8*(u.x*v.y+v.x*u.y) := by
  obtain ⟨k,x,y,b⟩ := u
  obtain ⟨l,s,t,c⟩ := v
  cases k <;> cases l <;> simp [Adj,Inside] at h
  all_goals
    try subst b
    try subst c
    norm_num [show J ≠ I by decide,show K ≠ I by decide,show M ≠ I by decide,show N ≠ I by decide,delta,row,Spoke.share,Row.previous,merge,Dq,Cq,pairKind,B,shares,C,D]
    ring

theorem delta_le (u v : Spoke) (h : Adj u v) (hu : u.ok) (hv : v.ok) :
    delta u v ≤ Cq u v := by
  have h' : (B (pairKind u v) : ℝ) ≤ 10000 * C (pairKind u v) := by
    exact_mod_cast (Nat.le.intro (margins (pairKind u v)).2)
  rw [delta_cost u v h,Cq]
  linarith only [mul_le_mul_of_nonneg_right h'
    (add_nonneg (mul_nonneg hu.1 hv.2) (mul_nonneg hv.1 hu.2))]

end CFMPA.Quant.Rows
