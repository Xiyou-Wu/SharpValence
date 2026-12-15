import Lean_Code.Proofs.Cover.Separated
import Lean_Code.Proofs.Hessian.Spokes

/-! R2 §8, lines 1862–1867. Rotate the chosen equatorial branch
without changing the common expansion tower. -/
noncomputable section
namespace CFMPA.Quant.Physical.Belt
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open scoped Classical
variable {V : Type} {D : Ball.Complex V} {a b : V} {d : ℕ}

def shift (i : Fin d) (k : ℕ) := if i.val + k < d then i.val + k else i.val + k - d

theorem shift_lt (i : Fin d) (k : ℕ) (hk : k < d) : shift i k < d := by
  unfold shift; split_ifs <;> omega

theorem shift_next (i : Fin d) (k : ℕ) (hk : k < d) :
    nxt d (shift i k) = shift i (nxt d k) := by
  unfold shift nxt; split_ifs <;> omega

variable (r : Belt D a b d)

def rotate (i : Fin d) : Belt D a b d where
  large := r.large
  p k := r.p (shift i k)
  faces _ := r.faces _
  inj k l hk hl h := by
    have e := r.inj _ _ (shift_lt i _ hk) (shift_lt i _ hl) h
    unfold shift at e
    split_ifs at e <;> omega
  belt k hk := by
    rw [←shift_next i k hk]
    exact r.belt _ (shift_lt i _ hk)

structure Circuit where
  start : Fin d → Begin D
  side : ∀ i u, (start i).ang.side u = pole a b u
  first : ∀ i, (start i).ang.c = r.p (nxt d i.val)
  last : ∀ i, (start i).ang.d = r.p i.val

theorem circuit [Fintype V] (ok : Qualified D) (long : LongConstruction D)
    (star : SeedStar.Single D a b) : Nonempty r.Circuit := by
  choose f ha hb hc hd using fun i => (r.rotate i).build ok long star
  refine ⟨⟨f,fun i u => ?_,fun i => ?_,fun i => ?_⟩⟩
  · cases u
    · exact ha i
    exact hb i
  · rw [hc]
    change r.p (shift i 1) = _
    congr 1;unfold shift nxt;split_ifs <;> omega
  rw [hd];change r.p (shift i 0) = _
  congr 1;unfold shift;split_ifs <;> omega

theorem next_bound (i : Fin d) : nxt d i.val < d := by
  unfold nxt;split_ifs <;> omega

namespace Circuit
variable {r} (c : r.Circuit)

theorem tri (i : Fin d) (u) :
    (c.start i).ang.tri u = {pole a b u,r.p (nxt d i.val),r.p i.val} := by
  rw [Ray.tri,c.first,c.last,c.side];ext;simp;tauto

theorem apart {i j : Fin d} (ne : i ≠ j) : Apart (c.start i).ang (c.start j).ang := by
  have hn := ne ∘ Fin.ext
  have hd := r.large
  have h (u v) : (c.start i).ang.tri u ≠ (c.start j).ang.tri v := by
    intro he
    rw [c.tri,c.tri] at he
    have hx := r.same_tri (next_bound i) i.isLt (next_bound j) j.isLt he
    have hy := r.same_tri (next_bound j) j.isLt (next_bound i) i.isLt he.symm
    have h1 := hx.2.2.resolve_right hn
    have h2 := hy.2.2.resolve_right (Ne.symm hn)
    unfold nxt at h1 h2
    split_ifs at h1 h2 <;> omega
  refine ⟨?_,h⟩
  intro he
  apply h false false
  rw [c.tri,c.tri]
  rw [Ray.edge,Ray.edge,c.first,c.last,c.first,c.last] at he
  rw [he]

end Circuit
end CFMPA.Quant.Physical.Belt

