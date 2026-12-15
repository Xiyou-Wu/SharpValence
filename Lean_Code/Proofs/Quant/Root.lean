import Lean_Code.Proofs.Quant.Advance

/-! Initial state on the two cones. The two three-active-edge faces
are covered by the same general condition: both radial ends omit the
apex, and each radial end has its leaf on the angular edge. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball
variable {V : Type} {D : Ball.Complex V}

abbrev Root := Option (Bool × Fin 7)

def root : Program Root where
  last i := if i.isSome then 3 else 4
  flow i := i.map fun x => x.1.toNat
  dir _ := false
  mark i u b := match i with
    | none => False
    | some (_,j) => Omit j u ∧ b = true
  same i j := i = j
  refl _ := rfl
  near i j u := match i,j with
    | some (a,m),some (b,n) => a = b ∧ StepTo m.val n.val u
    | _,_ => False

namespace Begin
variable (f : Begin D)

def rays : Root → Ray D
  | none => f.ang
  | some (b,i) => f.radial b i

theorem lengths (i : Root) : (f.rays i).last = root.last i := by
  rcases i with _|⟨b,i⟩ <;> simp [root,rays,Ray.last,f.ang_price,f.rad_price]

theorem uniqueness (i j : Root) (h : (f.rays i).edge = (f.rays j).edge) : i = j := by
  rcases i with _|⟨b,i⟩ <;> rcases j with _|⟨c,j⟩
  · rfl
  · exact (f.apart c j h.symm).elim
  · exact (f.apart b i h).elim
  · obtain ⟨hb,hi⟩ := f.distinct _ _ _ _ h
    rw [hb,hi]

theorem marked {i b u v} (h : (f.radial b i).tri u = f.ang.tri v) :
    root.Block f.rays (some (b,i)) none u := by
  have ho := (f.mixed b i u v h).1
  refine ⟨⟨true,ho,rfl⟩,rfl,?_⟩
  intro x y he
  refine ⟨ho,?_⟩
  cases x
  · have hc := f.ang.faces b
    cases y <;> simp [rays,Ray.endAt,f.center,hc.1.2.1.symm,hc.1.2.2.1.symm] at he
  rfl

theorem placed : root.Realizes f.rays := by
  refine ⟨f.lengths,?_,?_⟩
  · intro i j he
    rw [f.uniqueness i j he]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  intro i j u v hn ht
  rcases i with _|⟨b,i⟩ <;> rcases j with _|⟨c,j⟩
  · exact (hn rfl).elim
  · exact Or.inr (Or.inr (Or.inr (f.marked ht.symm)))
  · exact Or.inr (Or.inr (Or.inl (f.marked ht)))
  have ne : i ≠ j ∨ b ≠ c := by
    by_contra! h
    rw [h.1,h.2] at hn
    contradiction
  obtain ⟨rfl,h⟩ := f.common _ _ _ _ _ _ ne ht
  rcases h with ⟨he,rfl,rfl⟩|⟨he,rfl,rfl⟩|⟨ha,hb⟩
  · refine Or.inl ⟨⟨rfl,rfl,rfl,rfl,he⟩,(f.center b i).trans (f.center b j).symm,?_,?_⟩
    all_goals simp [Program.ban,root,Omit]; omega
  · refine Or.inl ⟨⟨rfl,rfl,rfl,rfl,he⟩,(f.center b i).trans (f.center b j).symm,?_,?_⟩
    all_goals simp [Program.ban,root,Omit]; omega
  exact Or.inr (Or.inl ⟨⟨true,ha,rfl⟩,⟨true,hb,rfl⟩⟩)

end Begin
end CFMPA.Quant.Physical
