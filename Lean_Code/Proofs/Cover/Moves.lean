import Lean_Code.Proofs.Cover.Subdivision

/-! The two elementary stellar moves satisfy the hypotheses for the
barycentric homeomorphism. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}

theorem face_move (R : Surface V) (A : Set V) (z : V) (card : A.ncard = 3)
    (free : ∀ t ∈ R, ¬ A ⊆ t) (new : fresh R z) (away : z ∉ A) :
    Nonempty (Move (R ∪ {A}) (R ∪ fan A z)) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := ncard_eq_three.mp card
  simp at away
  let A : Set V := {a,b,c}
  have eq : (↑({a,b,c} : Finset V) : Set V) = A := by simp [A]
  refine ⟨⟨{a,b,c},z,by simp [ab,ac,bc],by simpa using away,?_,?_,?_,?_,?_⟩⟩
  · rintro t (h|h)
    · exact new _ h
    rw [show t = {a,b,c} from h]
    simpa using away
  · rintro t (h|⟨x,hx,y,hy,ne,rfl⟩)
    · obtain ⟨i,hi,hn⟩ := not_subset.mp (free _ h)
      exact ⟨i,by simpa using hi,hn⟩
    by_contra! h
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    simp at ha hb hc
    grind
  · rintro t (h|h) hn
    · exact Or.inl h
    exact (hn ((eq.trans (show t = A from h).symm).subset)).elim
  · rintro t (h|h) ha i hi
    · exact (free t h (eq.symm.subset.trans ha)).elim
    rw [show t = {a,b,c} from h]
    right
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨b,by simp,c,by simp,bc,by ext;simp;grind⟩
    · exact ⟨a,by simp,c,by simp,ac,by ext;simp;grind⟩
    exact ⟨a,by simp,b,by simp,ab,by ext;simp;grind⟩
  · rintro t (h|⟨x,hx,y,hy,ne,rfl⟩)
    · exact ⟨t,Or.inl h,subset_insert _ _,fun hn => (new _ h hn).elim⟩
    refine ⟨A,Or.inr rfl,?_,fun _ => eq.subset⟩
    simp [A] at hx hy ⊢
    grind

theorem edge_move (R : Surface V) (x y a b z : V) (nd : [x,y,a,b].Nodup)
    (free : avoids R x y) (new : fresh R z) (away : z ∉ [x,y,a,b]) :
    Nonempty (Move (R ∪ pair x y a b) (R ∪ (pair x z a b ∪ pair z y a b))) := by
  simp at nd away
  refine ⟨⟨{x,y},z,by simp [nd.1.1],by simp [away],?_,?_,?_,?_,?_⟩⟩
  · rintro t (h|h)
    · exact new _ h
    intro hm
    have := pair_mem h hm
    grind
  · rintro t (h|h|h)
    · by_cases hx : x ∈ t
      · exact ⟨y,by simp,free t h hx⟩
      exact ⟨x,by simp,hx⟩
    · exact ⟨y,by simp,fun hv => by have := pair_mem h hv; grind⟩
    exact ⟨x,by simp,fun hv => by have := pair_mem h hv; grind⟩
  · rintro t (h|h) hn
    · exact Or.inl h
    rcases (show t = {x,y,a} ∨ t = {x,y,b} from h) with rfl|rfl <;> simp [Set.insert_subset_iff] at hn
  · rintro t (h|h) ht i hi
    · exact (free t h (ht (by simp)) (ht (by simp))).elim
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    right
    rcases (show t = {x,y,a} ∨ t = {x,y,b} from h) with rfl|rfl <;> rcases hi with rfl|rfl
    · exact Or.inr (Or.inl (by ext;simp;grind))
    · exact Or.inl (Or.inl (by ext;simp;grind))
    · exact Or.inr (Or.inr (by ext;simp;grind))
    exact Or.inl (Or.inr (by ext;simp;grind))
  · rintro t (h|h|h)
    · exact ⟨t,Or.inl h,subset_insert _ _,fun hn => (new _ h hn).elim⟩
    · rcases (show t = {x,z,a} ∨ t = {x,z,b} from h) with rfl|rfl
      · exact ⟨{x,y,a},Or.inr (Or.inl rfl),by simp [Set.insert_subset_iff],by simp [Set.insert_subset_iff]⟩
      exact ⟨{x,y,b},Or.inr (Or.inr rfl),by simp [Set.insert_subset_iff],by simp [Set.insert_subset_iff]⟩
    rcases (show t = {z,y,a} ∨ t = {z,y,b} from h) with rfl|rfl
    · exact ⟨{x,y,a},Or.inr (Or.inl rfl),by simp [Set.insert_subset_iff],by simp [Set.insert_subset_iff]⟩
    exact ⟨{x,y,b},Or.inr (Or.inr rfl),by simp [Set.insert_subset_iff],by simp [Set.insert_subset_iff]⟩

end CFMPA.Cover.Stellar
