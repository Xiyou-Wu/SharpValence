import Lean_Code.Foundations.Combinatorics.Paint

/-! Face transport of the three entrance numbers is equivalent to taking
the actual flag step G. The fourth number is forced by bijectivity. -/
noncomputable section
namespace CFMP7.Combinatorics.Dye
open Ball Flags Slot Finset
open scoped Classical
variable {T V : Type} {Q : Pairing T} {A C : Dye T V} {f : Flag T}
  {a b x y : V}

def third (f : Flag T) := vertex (back (localOf f))

def Entry (A : Dye T V) (f : Flag T) (a b x : V) :=
  A.tag = f.1.1 ∧ A.num a = endVertex f false ∧ A.num b = endVertex f true ∧
    A.num x = third f

theorem entry_exists (ab : A.num a ≠ A.num b) (ax : A.num a ≠ A.num x)
    (bx : A.num b ≠ A.num x) : ∃ f, Entry A f a b x ∨ Entry A f b a x := by
  have H : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ q : Local, (i = vertex q ∧ j = vertex (turn q) ∧ k = vertex (back q)) ∨
        (j = vertex q ∧ i = vertex (turn q) ∧ k = vertex (back q)) := by decide
  obtain ⟨q,h|h⟩ := H _ _ _ ab ax bx
  · exact ⟨liftAt A.tag q,.inl ⟨rfl,h⟩⟩
  · exact ⟨liftAt A.tag q,.inr ⟨rfl,h⟩⟩

theorem missing {i : Fin 4} (h : Entry A f a b x)
    (ha : A.num a ≠ i) (hb : A.num b ≠ i) (hx : A.num x ≠ i) : i = f.1.2 := by
  have H : ∀ q : Local, ∀ i, vertex q ≠ i → vertex (turn q) ≠ i →
      vertex (back q) ≠ i → i = q.1 := by decide
  rw [h.2.1] at ha
  rw [h.2.2.1] at hb
  rw [h.2.2.2] at hx
  exact H (localOf f) _ ha hb hx

theorem Entry.flip (h : Entry A f a b x)
    (ay : A.num a ≠ A.num y) (by' : A.num b ≠ A.num y) (xy : A.num x ≠ A.num y) :
    Entry A (B f) b a y :=
  ⟨h.1,h.2.2.1.trans (B_end f true).symm,h.2.1.trans (B_end f false).symm,
    (missing h ay by' xy).trans (congrArg (fun p => p.2.2.1)
      (other_vertices (localOf f))).symm⟩

theorem cross_end (Q : Pairing T) (f : Flag T) (s : Bool) :
    endVertex (G Q f) (!s) = Glue.transport Q f.1 (endVertex f s) := by
  unfold endVertex
  rw [G_end,Glue.transport_vertex]
  rfl

theorem cross_third (Q : Pairing T) (f : Flag T) :
    third (G Q f) = Glue.transport Q f.1 (third f) := by
  have h : prev (G Q f).2 = Q.perm f.1 (prev f.2) := by
    rw [show prev f.2 = next (next f.2) from (by decide : ∀ i, prev i = next (next i)) _,
      Q.reverses]
    rfl
  unfold third localOf back
  rw [h,Glue.transport_vertex]
  rfl

theorem Entry.cross (h : Entry A f a b x) (hs : Seam Q A C a b x) :
    Entry C (G Q f) b a x := by
  obtain ⟨i,j,hm,hv⟩ := hs
  obtain ⟨ha,ea⟩ := hv a (by simp)
  obtain ⟨hb,eb⟩ := hv b (by simp)
  obtain ⟨hx,ex⟩ := hv x (by simp)
  have he : (A.tag,i) = f.1 := Prod.ext h.1 (missing h ha hb hx)
  rw [he] at hm ea eb ex
  exact ⟨congrArg Prod.fst hm.symm,
    eb.trans ((congrArg _ h.2.2.1).trans (cross_end Q f true).symm),
    ea.trans ((congrArg _ h.2.1).trans (cross_end Q f false).symm),
    ex.trans ((congrArg _ h.2.2.2).trans (cross_third Q f).symm)⟩

theorem Entry.seam (h : Entry A f a b x) (g : Entry C (G Q f) b a x) :
    Seam Q A C a b x := by
  have he : (A.tag,f.1.2) = f.1 := Prod.ext h.1 rfl
  have ne : ∀ i j, vertex (i,j) ≠ i := by decide
  refine ⟨f.1.2,(Q.mate f.1).2,?_,?_⟩
  · rw [he]
    exact Prod.ext g.1.symm rfl
  intro v hv
  rw [he]
  rcases hv with rfl|rfl|rfl
  · rw [h.2.1,g.2.2.1]
    exact ⟨ne _ _,cross_end Q f false⟩
  · rw [h.2.2.1,g.2.1]
    exact ⟨ne _ _,cross_end Q f true⟩
  rw [h.2.2.2,g.2.2.2]
  exact ⟨ne _ _,cross_third Q f⟩

theorem Seam.swap (h : Seam Q A C a b x) : Seam Q A C b a x :=
  h.reorder (by simp) (by simp) (by simp)

theorem Entry.step (h : Entry A f a b x) (hs : Seam Q A C a b y)
    (ay : A.num a ≠ A.num y) (by' : A.num b ≠ A.num y) (xy : A.num x ≠ A.num y) :
    Entry C (G Q (B f)) a b y :=
  (h.flip ay by' xy).cross hs.swap

theorem Entry.close (h : Entry A f a b x) (h' : Entry C (G Q (B f)) a b y)
    (ay : A.num a ≠ A.num y) (by' : A.num b ≠ A.num y) (xy : A.num x ≠ A.num y) :
    Seam Q A C a b y :=
  ((h.flip ay by' xy).seam h').swap

theorem Entry.edge (h : Entry A f a b x) :
    Glue.lookup (Flags.edge Q) A.tag (A.num a) (A.num b) = Flags.edge Q f := by
  rw [h.1,h.2.1,h.2.2.1]
  exact Glue.lookup_vertex (edge_connected Q) f.1 f.2

end CFMP7.Combinatorics.Dye

