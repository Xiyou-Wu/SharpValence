import Lean_Code.Foundations.Flow.WaveSeeds

/-! Count the common neighbours of three mutually adjacent vertices
    and the possible competitors for a selected port at a spoke. -/
namespace CFMP7.Flow.Wave
open Ball Ball.StarBlock Curvature Combinatorics Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z u v : V}

def third (D : Ball.Complex V) (x y z : V) :=
  univ.filter (fun u => Edge D x u ∧ Edge D y u ∧ Edge D z u)

theorem mem_third : u ∈ third D x y z ↔ Edge D x u ∧ Edge D y u ∧ Edge D z u :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem third_bound (hl : LongConstruction D) (q : Qualified D)
    (hf : face D x y z) : (third D x y z).card ≤ 2 := by
  let m : ↥(link D x y) := ⟨z,mem_link.mpr hf⟩
  have H (i : ↥(third D x y z)) : ∃ t : StarBlock D x y,
      z ∈ Set.range t.val ∧ i.val ∈ Set.range t.val ∧
        Set.range t.val = {x,y,z,i.val} := by
    obtain ⟨h1,h2,h3⟩ := mem_third.mp i.property
    obtain ⟨xy,xz,xu,yz,yu,zu,t,ht,hx,hy,hz,hu⟩ :=
      clique (from_long hl) hl.shell (front hf) (front (edge_symm hf)) h1
        (front (turn hf)) h2 h3
    exact ⟨⟨t,mem_filter.mpr ⟨ht,hx,hy⟩⟩,hz,hu,
      exact_range (D.simple _ ht) hx hy hz hu xy xz xu yz yu zu⟩
  choose t ht using H
  let b (i : ↥(third D x y z)) := decide (plus hf.1 (t i) = m)
  have he (i j) (h : b i = b j) : t i = t j := by
    have hh : plus hf.1 (t i) = m ↔ plus hf.1 (t j) = m := by simpa [b] using h
    by_cases h1 : plus hf.1 (t i) = m
    · exact plus_inj q hf.1 (h1.trans (hh.mp h1).symm)
    have h2 := ((t i).split hf.1 m (ht i).1).resolve_left h1
    have h3 := ((t j).split hf.1 m (ht j).1).resolve_left (mt hh.mpr h1)
    exact minus_inj q hf.1 (h2.trans h3.symm)
  have inj : Function.Injective b := by
    intro i j h
    have hi := (ht i).2.1
    rw [he i j h,(ht j).2.2] at hi
    obtain ⟨a,c,d⟩ := mem_third.mp i.property
    exact Subtype.ext (by simpa [a.1.symm,c.1.symm,d.1.symm] using hi)
  simpa using Fintype.card_le_of_injective b inj

def outside (D : Ball.Complex V) (x y z : V) :=
  link D x z \ insert y (third D x y z)

theorem outside_mem (h : u ∈ outside D x y z) :
    face D x z u ∧ u ≠ y ∧ ¬Edge D y u := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  have hf := mem_link.mp ha
  simp only [mem_insert,not_or] at hb
  exact ⟨hf,hb.1,fun hy => hb.2 (mem_third.mpr
    ⟨front (edge_symm hf),hy,front (turn hf)⟩)⟩

theorem outside_card (hl : LongConstruction D) (q : Qualified D)
    (hf : face D x y z) (hi : inner D x z) : 4 ≤ (outside D x y z).card := by
  have h1 := third_bound hl q hf
  have h2 := card_insert_le y (third D x y z)
  have h3 := (hl.high _ _ hi).trans (valence_le_link q hi.1)
  exact le_trans (by omega) (le_card_sdiff (insert y (third D x y z)) (link D x z))

def rivals (D : Ball.Complex V) (x y z : V) :=
  (third D x y z).biUnion (fun v => (third D x z v).erase y)

theorem rivals_card (hl : LongConstruction D) (q : Qualified D)
    (hf : face D x y z) : (rivals D x y z).card ≤ 2 := by
  unfold rivals
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v ∈ third D x y z, 1 := by
      refine sum_le_sum ?_
      intro v hv
      obtain ⟨a,b,c⟩ := mem_third.mp hv
      have hh := third_bound hl q (flag (from_long hl) hl.shell (front (edge_symm hf)) c a)
      have hy : y ∈ third D x z v :=
        mem_third.mpr ⟨front hf,(front (turn hf)).flip,b.flip⟩
      rw [card_erase_of_mem hy]
      omega
    _ ≤ 2 := by simpa using third_bound hl q hf

theorem competitor (hl : LongConstruction D) (hz : face D x y z) (hv : face D x y v)
    (hu : u ∈ outside D x y z) (h' : u ∈ outside D x y v) (hne : z ≠ v) :
    Edge D z v ∧ u ∈ rivals D x y z := by
  obtain ⟨h1,h2,h3⟩ := outside_mem hu
  have h4 := (outside_mem h').1
  have he := (square (from_long hl) hl.shell (front (turn hz)) (front (turn h1))
    (front (turn h4)).flip (front (turn hv)).flip h2.symm hne).resolve_left h3
  exact ⟨he,mem_biUnion.mpr ⟨v,mem_third.mpr ⟨front (edge_symm hv),front (turn hv),he⟩,
    mem_erase.mpr ⟨h2,mem_third.mpr ⟨front (edge_symm h1),front (turn h1),front (turn h4)⟩⟩⟩⟩

end
end CFMP7.Flow.Wave
