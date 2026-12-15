import Lean_Code.Foundations.Flow.WaveNeighbors

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z u v w : V}

def Options (D : Ball.Complex V) (x y z : V) (d : Fin 4 → V) :=
  Function.Injective d ∧ ∀ i, d i ∈ outside D x y z ∧
    (d i ∈ rivals D x y z → i = 2 ∨ i = 3)

theorem options (hl : LongConstruction D) (q : Qualified D)
    (hf : face D x y z) (hi : inner D x z) : ∃ d, Options D x y z d := by
  let S := outside D x y z
  let T := rivals D x y z
  have hs : 4 ≤ S.card := outside_card hl q hf hi
  have ht : T.card ≤ 2 := rivals_card hl q hf
  obtain ⟨a,inj,ma⟩ := link_embedding (n:=2) (S \ T) ((show 2 ≤ S.card-T.card by omega).trans
    (le_card_sdiff _ _))
  have hr : (univ.image a).card = 2 := by simp [card_image_of_injective _ inj]
  obtain ⟨b,inj',mb⟩ := link_embedding (n:=2) (S \ univ.image a)
    ((show 2 ≤ S.card-(univ.image a).card by omega).trans (le_card_sdiff _ _))
  have h1 (i) := (mem_sdiff.mp (ma i)).1
  have h2 (i) := (mem_sdiff.mp (ma i)).2
  have h3 (i) := (mem_sdiff.mp (mb i)).1
  have h4 (i j) : a i ≠ b j := fun he => (mem_sdiff.mp (mb j)).2
    (mem_image.mpr ⟨i,mem_univ _,he⟩)
  refine ⟨![a 0,a 1,b 0,b 1],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h4,Ne.symm (h4 _ _),inj.eq_iff,inj'.eq_iff]
  intro i
  fin_cases i
  · exact ⟨h1 _,fun h => (h2 _ h).elim⟩
  · exact ⟨h1 _,fun h => (h2 _ h).elim⟩
  · exact ⟨h3 _,fun _ => .inl rfl⟩
  · exact ⟨h3 _,fun _ => .inr rfl⟩

omit [Fintype V] in
theorem no_link_triangle (hl : LongConstruction D)
    (hz : face D x y z) (hv : face D x y v) (hw : face D x y w)
    (zv : Edge D z v) (zw : Edge D z w) (vw : Edge D v w) : False := by
  obtain ⟨xy,xz,xv,yz,yv,zv',t,ht,tx,ty,tz,tv⟩ := clique (from_long hl) hl.shell
    (front hz) (front (edge_symm hz)) (front (edge_symm hv))
    (front (turn hz)) (front (turn hv)) zv
  have he := exact_range (D.simple _ ht) tx ty tz tv xy xz xv yz yv zv'
  apply no_extension (from_long hl) hl.shell ht w
  intro i
  have hi : t i ∈ Set.range t := ⟨i,rfl⟩
  rw [he] at hi
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with h|h|h|h <;> rw [h]
  · exact (front (edge_symm hw)).flip
  · exact (front (turn hw)).flip
  · exact zw.flip
  exact vw.flip

theorem at_most_two (hl : LongConstruction D)
    (hz : face D x y z) (hv : face D x y v) (hw : face D x y w)
    (h1 : u ∈ outside D x y z) (h2 : u ∈ outside D x y v)
    (h3 : u ∈ outside D x y w) (hne : z ≠ v) : w = z ∨ w = v := by
  by_contra! h
  exact no_link_triangle hl hz hv hw (competitor hl hz hv h1 h2 hne).1
    (competitor hl hz hw h1 h3 h.1.symm).1 (competitor hl hv hw h2 h3 h.2.symm).1

theorem separate (h1 : u ∈ outside D x y z) (h2 : u ∈ outside D y x v) : False :=
  (outside_mem h1).2.2 (front (edge_symm (outside_mem h2).1))

end
end CFMP7.Flow.Wave
