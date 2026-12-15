import Lean_Code.Foundations.Combinatorics.PaintTravel

/-! Read the actual ordered fan at a boundary edge. Each consecutive
sector is identified by the original face pairing, so its entrance flag
is obtained by one step of the original walk. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Flags Finset Winding.Relative
open scoped Classical
variable {T V : Type} {D E : Ball.Complex V} {t : Tet V} {Q : Pairing T}
  {a b x y u v : V} {k : ℕ}

def Dye.edge (Q : Pairing T) (A : Dye T V) (x y : V) :=
  Glue.lookup (Flags.edge Q) A.tag (A.num x) (A.num y)

theorem Dye.edge_symm (Q : Pairing T) (A : Dye T V) (x y : V) :
    A.edge Q x y = A.edge Q y x := Glue.lookup_symm _ _ _ _

namespace AxisPath

variable (s : AxisPath D a b x y k)

def sel (i : Fin (k+1)) := (s.chain i).choose
theorem mem (i : Fin (k+1)) : s.sel i ∈ D.blocks := (s.chain i).choose_spec.1
theorem rng (i : Fin (k+1)) : Set.range (s.sel i) = Set.range (s.c.seg i) :=
  (s.chain i).choose_spec.2

theorem sel_inj : Function.Injective s.sel := by
  intro i j h
  exact s.c.seg_inj (by rw [← s.rng,← s.rng,h])

theorem member (i : Fin (k+1)) : contains (s.sel i) a b ∧
    s.c.path i.castSucc ∈ Set.range (s.sel i) ∧ s.c.path i.succ ∈ Set.range (s.sel i) := by
  unfold contains
  rw [s.rng]
  exact ⟨⟨⟨0,rfl⟩,⟨1,rfl⟩⟩,⟨2,rfl⟩,⟨3,rfl⟩⟩

theorem start : Triple (s.sel 0) a b x := by
  have he : s.c.path ((0 : Fin (k+1)).castSucc) = x := s.c.left_end
  obtain ⟨j,hj⟩ := (s.member 0).2.1
  exact ⟨(s.member _).1,j,hj.trans he⟩

theorem last_triple : Triple (s.sel (Fin.last k)) a b y := by
  have he : s.c.path (Fin.last k).succ = y := s.c.right_end
  obtain ⟨j,hj⟩ := (s.member (Fin.last k)).2.2
  exact ⟨(s.member _).1,j,hj.trans he⟩

variable (p : Paint Q D)

theorem seam (i : Fin k) :
    Dye.Seam Q (p.dye (s.sel i.castSucc)) (p.dye (s.sel i.succ)) a b
      (s.c.path i.castSucc.succ) := by
  have h := s.member i.castSucc
  have g := s.member i.succ
  have hk := s.c.away i.castSucc.succ
  exact p.across _ (s.mem _) _ (s.mem _) (s.sel_inj.ne Fin.castSucc_lt_succ.ne) _ _ _
    ⟨s.c.axis,hk.1.symm,hk.2.symm,_,s.mem _,h.1,h.2.2⟩ ⟨h.1,h.2.2⟩ ⟨g.1,g.2.1⟩

def axis (s : AxisPath D a b x y k) (p : Paint Q D) :=
  (p.dye (s.sel 0)).edge Q a b

def Aligned (s : AxisPath D a b x y k) (p : Paint Q D)
    (u v : V) (f : Flag T) (i : Fin (k+1)) :=
  Dye.Entry (p.dye (s.sel i)) (Links.walk Flags.B (Flags.G Q) f i.val) u v
    (s.c.path i.castSucc)

theorem apart_num (i : Fin (k+1)) :
    let A := p.dye (s.sel i)
    let w := s.c.path i.succ
    A.num a ≠ A.num w ∧ A.num b ≠ A.num w ∧ A.num (s.c.path i.castSucc) ≠ A.num w := by
  have hi := p.inj _ (s.mem i)
  obtain ⟨⟨ha,hb⟩,hx,hy⟩ := s.member i
  exact ⟨hi.ne ha hy (s.c.away _).1.symm,hi.ne hb hy (s.c.away _).2.symm,
    hi.ne hx hy (s.c.inj.ne Fin.castSucc_lt_succ.ne)⟩

theorem ordered :
    ∃ f : Flag T, Flags.edge Q f = s.axis p ∧
      ((∀ i, s.Aligned p a b f i) ∨ ∀ i, s.Aligned p b a f i) := by
  have hi := p.inj _ (s.mem 0)
  obtain ⟨⟨ha,hb⟩,hx,_⟩ := s.member 0
  have hu := s.c.away ((0 : Fin (k+1)).castSucc)
  obtain ⟨f,h|h⟩ := Dye.entry_exists (hi.ne ha hb s.c.axis)
    (hi.ne ha hx hu.1.symm) (hi.ne hb hx hu.2.symm)
  · refine ⟨f,(Dye.Entry.edge (Q:=Q) h).symm,.inl ?_⟩
    intro i
    refine Fin.induction h ?_ i
    intro j ih
    obtain ⟨h₁,h₂,h₃⟩ := s.apart_num p j.castSucc
    exact Dye.Entry.step ih (s.seam p j) h₁ h₂ h₃
  · refine ⟨f,(Dye.Entry.edge (Q:=Q) h).symm.trans (Dye.edge_symm _ _ _ _),.inr ?_⟩
    intro i
    refine Fin.induction h ?_ i
    intro j ih
    obtain ⟨h₁,h₂,h₃⟩ := s.apart_num p j.castSucc
    exact Dye.Entry.step ih (s.seam p j).swap h₂ h₁ h₃

theorem edge_same (ht : t ∈ D.blocks) (hc : contains t a b) :
    (p.dye t).edge Q a b = s.axis p := by
  obtain ⟨i,hi⟩ := s.allSeg _ ht hc
  have eq := D.once _ ht _ (s.mem i) (hi.trans (s.rng i).symm)
  rw [eq]
  obtain ⟨f,he,h|h⟩ := s.ordered p
  · exact (Dye.Entry.edge (Q:=Q) (h i)).trans ((Links.walk_constant _ _ _
      (edge_connected Q).b (edge_connected Q).g _ i.val).trans he)
  · rw [Dye.edge_symm]
    exact (Dye.Entry.edge (Q:=Q) (h i)).trans ((Links.walk_constant _ _ _
      (edge_connected Q).b (edge_connected Q).g _ i.val).trans he)

end AxisPath
end CFMP7.Combinatorics

