import Lean_Code.Proofs.Quant.Matched
import Lean_Code.Proofs.Cover.Splitting
import Lean_Code.Proofs.Cover.RadialIdentity

/-! R2 Proposition 5.1. Identify the three walk laws with the
physical ticket sums and identify the initial eight colored edges. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset Law
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}
variable (a : Address w V)

theorem angle_paths (n) {p} (hp : p ∈ a.pathLaw none n) :
    0 ≤ p.1 ∧ connects a.flow n (a.terminal 0) p.2 (a.terminal 6) := by
  obtain ⟨hn,_,x,hx,hc⟩ := walks _ _ _ hp
  change Root at x
  have he := weight_only none 0 x hx.ne'
  change root.flow x = none at he
  rw [first_term,last_term]
  rcases x with _|⟨b,i⟩
  · exact ⟨hn,hc⟩
  contradiction

theorem side_paths (s : Bool) (n) {p} (hp : p ∈ a.pathLaw (some s.toNat) n) :
    0 ≤ p.1 ∧ ∃ j, connects a.flow n (a.pole s) p.2 (a.terminal j) := by
  obtain ⟨hn,_,x,hx,hc⟩ := walks _ _ _ hp
  change Root at x
  have he := weight_only _ 0 x hx.ne'
  change root.flow x = some s.toNat at he
  rcases x with _|⟨b,i⟩
  · contradiction
  have eq : b = s := by cases b <;> cases s <;> simp [root] at *
  subst b
  refine ⟨hn,i,?_⟩
  rw [pole,a.term_eq s,← w.start.center s i]
  exact hc

theorem vertex_expectation (k) (n m) (v) (hv : v ∈ a.G n) (hm : n < m) :
    avg (a.pathLaw k m) (fun xs => ((xs.map (a.dst m)).count v : ℝ)) =
      a.flow.b (weight k) v := by
  apply visits a.flow (weight k) (a.good k) hv _ hm
  intro x hx
  exact (mem_sdiff.mp hv).2 (a.mem.mpr ⟨_,hx⟩)

def arrow (n) (x : X n) := (a.src n x,a.dst n x)

theorem edge_expectation (k) (n) (e : V × V) :
    avg (a.pathLaw k n) (fun xs => (@List.count _ instBEqOfDecidableEq e (xs.map (a.arrow n)) : ℝ)) =
      ∑ x, if a.arrow n x = e then weight k n x else 0 :=
  observed _ _ (a.good k) n (a.arrow n) e

def coloredApex (s : Bool) (i : Fin 4) := (CFMPA.Radial.loc a s (CFMPA.Radial.apex i)).val

open CFMPA.Radial in
theorem issue (s i k) :
    ∃ x : X 1, a.arrow 1 x = (a.coloredApex s i,a.terminal (endpt i k)) ∧
      0.028 ≤ radial s 1 x ∧ ∀ y : X 1,
        dye s i k 1 y = if x = y then 0.028 else 0 := by
  let x : X 1 := ticket s true (apex i) (endpt i k)
  have e (y : X 1) : dye s i k 1 y = if x = y then 0.028 else 0 := by
    change dyeStart s i k y = _
    rw [dye_ticket]
  obtain ⟨hs,hd⟩ := (start_end a s (charged_live i k)).2.2
  refine ⟨x,Prod.ext hs (hd.trans (a.term_eq s _).symm),?_,e⟩
  have h := dye_le s i k 1 x
  rw [e,if_pos rfl] at h
  exact h

def remainder (s : Bool) (v) :=
  a.flow.b (radial s) v - a.flow.after 1 (tint s) v

theorem remainder_eq (n c) :
    ∑ v ∈ a.bucket false (n+1) c, a.remainder false v =
    ∑ v ∈ a.bucket true (n+1) (swapPos (n+1) c), a.remainder true v := by
  simp only [remainder,sum_sub_distrib,a.splitting.match_total,a.bucket_tint,
    group_tint_swap false]
  rfl

end CFMPA.Quant.Physical.Tower.Address
