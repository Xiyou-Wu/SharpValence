import Lean_Code.Proofs.Quant.CycleRoot
import Lean_Code.Proofs.Hessian.Spokes

/-! R2 §8. Both polar lists use the entire equator at arbitrary
valence. Their unique junctions are exactly the cyclic adjacencies. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Belt
open scoped Classical

variable {V : Type} {B : Ball.Complex V} {a b : V} {d : Size}

private theorem next_inj (i : Fin d.val) : Function.Injective (next d i) := by
  intro u v h
  have hd := d.property
  have he := congrArg Fin.val h
  cases u <;> cases v <;> first | rfl | skip
  all_goals simp only [next,nxt,prev,Bool.false_eq_true,↓reduceIte] at he
  all_goals split_ifs at he <;> omega

private theorem outer_cycle (r : Belt B a b d.val) (star : SeedStar.Single B a b)
    (s : Bool) (i : Fin d.val) (u : Bool) :
    outer B (pole a b s) (r.p i.val) (r.p (next d i u).val) := by
  cases u
  · have h := r.outside star _ (next d i false).isLt s
    rw [show (next d i false).val = prev d.val i.val from rfl,next_prev r.large i.isLt] at h
    exact Roof.outer_reorder h (by ext; simp [next]; tauto) (r.off _ _) (r.off _ _) h.1.1.symm
  have h := r.outside star _ i.isLt s
  exact Roof.outer_reorder h (by ext; simp [next]; tauto) (r.off _ _) (r.off _ _) h.1.1

theorem start [Fintype V] (r : Belt B a b d.val) (ok : Qualified B)
    (long : LongConstruction B) (star : SeedStar.Single B a b) :
    ∃ f : Root d → Ray B, (root d).Realizes f ∧ (∀ s j, (f (s,j)).c = Belt.pole a b s) ∧
      (∀ s j, (f (s,j)).d = r.p j.val) := by
  have price (s : Bool) (i : Fin d.val) : valence B (pole a b s) (r.p i.val) = 2 := by
    refine SeedStar.spoke_count ok star.axis (r.faces _) (fun _ hm _ => star.cover _ hm) ?_
    cases s <;> simp [pole]
  have hi (i : Fin d.val) : Function.Injective (fun u => r.p (next d i u).val) :=
    fun u v h => next_inj i (Fin.ext (r.inj _ _ (next d i u).isLt (next d i v).isLt h))
  have all (s : Bool) (i : Fin d.val) (z : V) (hz : outer B (pole a b s) (r.p i.val) z) :
      ∃ u, r.p (next d i u).val = z := by
    obtain ⟨l,k,m,⟨p⟩⟩ := long.shell.path _ _ ⟨z,hz⟩
    have hh := p.ends (outer_cycle r star s i false)
    have hh' := p.ends (outer_cycle r star s i true)
    have hn : r.p (next d i false).val ≠ r.p (next d i true).val := (hi i).ne (by decide)
    have ha := p.ends hz
    by_cases h : r.p (next d i false).val = z
    · exact ⟨false,h⟩
    exact ⟨true,by grind⟩
  let f : Root d → Ray B := fun ⟨s,i⟩ =>
    ⟨pole a b s,r.p i.val,fun u => r.p (next d i u).val,hi i,outer_cycle r star s i,
      all s i,(price s i).le.trans (by decide)⟩
  refine ⟨f,⟨?_,?_,?_⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  · rintro ⟨s,i⟩
    change 5 - valence B (pole a b s) (r.p i.val) = 3
    rw [price]
  · rintro ⟨s,i⟩ ⟨t,j⟩ he
    have eq : ({pole a b s,r.p i.val,r.p i.val} : Set V) =
        {pole a b t,r.p j.val,r.p j.val} := by simpa [f,Ray.edge] using he
    have h := r.same_tri i.isLt i.isLt j.isLt j.isLt eq
    have hs := h.1
    have hi' := Fin.ext (or_self_iff.mp h.2.1) (a:=i) (b:=j)
    subst t j
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  rintro ⟨s,i⟩ ⟨t,j⟩ u v hn he
  have h := r.same_tri i.isLt (next d i u).isLt j.isLt (next d j v).isLt he
  have h' := r.same_tri j.isLt (next d j v).isLt i.isLt (next d i u).isLt he.symm
  have hs := h.1
  subst t
  have ne : i.val ≠ j.val := fun e => hn (by rw [show i = j from Fin.ext e])
  have e : j = next d i u := Fin.ext (h'.2.1.resolve_left ne.symm)
  have e' : i = next d j v := Fin.ext (h.2.1.resolve_left ne)
  have ev : v = !u := next_inj j (by rw [← e',e,flip])
  exact .inl ⟨⟨ev,rfl,rfl,Prod.ext rfl e⟩,rfl,fun ⟨_,hh⟩ => hh,fun ⟨_,hh⟩ => hh⟩

end CFMPA.Quant.Physical.Cycle
