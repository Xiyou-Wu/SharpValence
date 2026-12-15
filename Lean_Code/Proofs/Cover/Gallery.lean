import Lean_Code.Proofs.Cover.Distinct

/-! R2 §3 lines 378–385. Face propagation inside the star of an
arbitrary simplex L of a shellable complex. For a hinge, the two
freshly joined tips cannot both belong to the old simplex. -/
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Ball CFMP7.Combinatorics
open Set
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {L : Set V}

def Joins (L : Set V) (u v : Tet V) : Prop :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x ∈ range u ∧ y ∈ range u ∧ z ∈ range u ∧
    x ∈ range v ∧ y ∈ range v ∧ z ∈ range v ∧ L ⊆ {x,y,z}

private theorem previous {x y z w : V} (ho : outer D x y z)
    (ht : range t = {x,y,z,w}) (hL : L ⊆ range t) (hn : w ∉ L) :
    ∃ b ∈ D.blocks, Joins L t b := by
  obtain ⟨xy,xz,yz,b,hb,⟨hx,hy⟩,hz⟩ := ho.1
  refine ⟨b,hb,x,y,z,xy,xz,yz,by simp [ht],by simp [ht],by simp [ht],hx,hy,hz,?_⟩
  intro u hu
  have H := hL hu
  simp only [ht,mem_insert_iff,mem_singleton_iff] at H ⊢
  rcases H with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  exact (hn (h ▸ hu)).elim

def Complete (D : Ball.Complex V) (L : Set V) (test : Tet V → Prop) :=
  ∀ a ∈ D.blocks, L ⊆ range a → ∀ b ∈ D.blocks, L ⊆ range b → (test a ↔ test b)

theorem propagate {D : Ball.Complex V} (hs : Shellable D) (L : Set V) (test : Tet V → Prop)
    (step : ∀ a ∈ D.blocks, ∀ b ∈ D.blocks, Joins L a b → (test a ↔ test b)) :
    Complete D L test := by
  have attach {old new : Ball.Complex V} {t : Tet V}
      (hb : new.blocks = insert t old.blocks)
      (hprev : L ⊆ range t → ∀ b ∈ old.blocks, L ⊆ range b → ∃ d ∈ old.blocks, Joins L t d)
      (ih : old.blocks ⊆ D.blocks → Complete old L test)
      (sub : new.blocks ⊆ D.blocks) : Complete new L test := by
    unfold Complete
    rw [hb] at sub ⊢
    have H := ih ((Finset.subset_insert _ _).trans sub)
    have agree (ht : L ⊆ range t) (b) (h : b ∈ old.blocks) (hL : L ⊆ range b) :
        test t ↔ test b := by
      obtain ⟨d,hd,hj⟩ := hprev ht b h hL
      apply (step t (sub (Finset.mem_insert_self _ _)) d (sub (Finset.mem_insert_of_mem hd)) hj).trans
      refine H d hd ?_ b h hL
      obtain ⟨x,y,z,_,_,_,_,_,_,hx,hy,hz,hs⟩ := hj
      intro p hp
      rcases (show p = x ∨ p = y ∨ p = z by simpa using hs hp) with rfl|rfl|rfl <;> assumption
    intro a ha hLa b hb hLb
    rcases Finset.mem_insert.mp ha with rfl|ha1 <;> rcases Finset.mem_insert.mp hb with rfl|hb1
    · exact Iff.rfl
    · exact agree hLa b hb1 hLb
    · exact (agree hLb a ha1 hLa).symm
    exact H a ha1 hLa b hb1 hLb
  suffices ∀ E : Ball.Complex V, Shellable E → E.blocks ⊆ D.blocks → Complete E L test from
    this D hs (by rfl)
  intro E hE
  induction hE with
  | single hb => simp [Complete,hb]
  | cap _ ho fresh hb hr ih =>
    refine attach hb (fun ht b hb hL => previous ho hr ht (fun h => fresh b hb (hL h))) ih
  | @hinge old new t a b c d _ hc hd fresh hb hr _ ih =>
    refine attach hb ?_ ih
    intro ht z hz hL
    by_cases h : d ∈ L
    · have h' : c ∉ L := fun he => fresh z hz ⟨hL he,hL h⟩
      exact previous hd (by rw [hr];ext;simp [or_comm]) ht h'
    exact previous hc hr ht h

end CFMPA.Cover.Charts
