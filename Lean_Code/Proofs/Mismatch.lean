import Lean_Code.Proofs.Distribution
import Lean_Code.Proofs.Family.Construction

/-! R2 L173. The all-B cyclic word gives a single short slot and an
opposite pair of short slots in two different blocks. -/
noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Cell
open Local Global Volume Real

theorem prescribed (b : Cell.Six) (hb : Pos7 b) :
    ∃! x : Cell.Six, x ∈ Hessian.domain ∧ angle x = b := by
  obtain ⟨hl,ha,_⟩ := volume_at hb
  refine ⟨_,⟨hl,ha⟩,fun y hy => ?_⟩
  rw [← hy.2,Hessian.invLength_left _ hy.1]

private theorem law_inj {a b c d : ℝ} (h : law a b c ≠ 0) (e : law a b c = law a b d) :
    c = d := by
  have hn : √((1-a^2)*(1-b^2)) ≠ 0 := by
    intro hz
    simp [law,hz] at h
  exact add_left_cancel ((div_left_inj' hn).mp e)

namespace Family
open scoped Classical
variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 800000 in
theorem mismatch (hn : 2 ≤ n) (w : Word n) (i : ZMod n) (hi : w i = true) :
    let P := pairing w
    let x := beta P (i,0)
    let y := beta P (i,1)
    read P ((i,0),0) = read P ((i,1),1) ∧ x 0 = y 1 ∧
    Hessian.invLength x 0 ≠ Hessian.invLength y 1 := by
  intro P x y
  let s := ell P (ofBool w true)
  let t := ell P (ofBool w false)
  have ex : x = ![s,t,t,t,t,t] := by
    funext j
    change ell (pairing w) (read (pairing w) ((i,0),j)) = _
    rw [read_formula,hi]
    fin_cases j <;> rfl
  have ey : y = ![t,s,t,t,s,t] := by
    funext j
    change ell (pairing w) (read (pairing w) ((i,1),j)) = _
    rw [read_formula,hi]
    fin_cases j <;> rfl
  refine ⟨?_,by rw [ex,ey]; rfl,?_⟩
  · dsimp [P]
    rw [read_formula,read_formula,hi]
    rfl
  obtain ⟨hx,ax,_⟩ := volume_at (beta_pos7 P (seven w hn) (i,0))
  obtain ⟨hy,ay,_⟩ := volume_at (beta_pos7 P (seven w hn) (i,1))
  have rx := recover_block _ hx.1 hx.2 0
  have ry := recover_block _ hy.1 hy.2 1
  change angle (Hessian.invLength x) = x at ax
  change angle (Hessian.invLength y) = y at ay
  rw [ax] at rx
  rw [ay] at ry
  intro he
  have eq : recover x 0 = recover y 1 := rx.trans ((congrArg cosh he).trans ry.symm)
  have hp : recover x 0 ≠ 0 := by rw [rx]; exact (cosh_pos _).ne'
  rw [ex,ey] at eq
  rw [ex] at hp
  let u := cos s
  let v := cos t
  let a := law u v v
  change law a a (law v v v) = law a a (law v v u) at eq
  change law a a (law v v v) ≠ 0 at hp
  have hv : 0 < t ∧ t < π := by
    have H := hx.2 1
    rw [ax,ex] at H
    exact H
  have hu : 0 < s ∧ s < π := by
    have H := hx.2 0
    rw [ax,ex] at H
    exact H
  have hnz : √((1-v^2)*(1-v^2)) ≠ 0 := by
    have hs : 0 < 1-v^2 := by
      rw [show v = cos t from rfl, ← sin_sq]
      exact sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hv.1 hv.2)
    positivity
  have hh : cos t = cos s := add_left_cancel ((div_left_inj' hnz).mp (law_inj hp eq))
  have heq : t = s := by
    simpa only [arccos_cos hv.1.le hv.2.le,arccos_cos hu.1.le hu.2.le] using congrArg arccos hh
  have hd := ell_injective P heq
  dsimp [P] at hd
  rw [degree_eq,degree_eq] at hd
  simp at hd
  omega

end Family
end CFMPA
