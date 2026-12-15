import Lean_Code.Foundations.Combinatorics.Ridge

/-! R1 §1. One generation of growth. Simultaneously attach prescribed
    boundary face caps, then close prescribed boundary axes at prescribed
    degrees. The supports of the new tetrahedra are controlled. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball AxisPath Finset
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}

structure Collar (D : Ball.Complex V) (F I : Type) where
  r : Roof D F
  a : I → V
  b : I → V
  x : I → V
  y : I → V
  k : I → ℕ
  p : ∀ i, AxisPath D (a i) (b i) (x i) (y i) (k i)
  short : ∀ i, k i ≤ 2
  once : ∀ i j, ((a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j)) → i = j
  f : I → F
  g : I → F
  left : ∀ i, r.base (f i) = {a i,b i,x i}
  right : ∀ i, r.base (g i) = {a i,b i,y i}
  degree : I → ℕ
  high : ∀ i, 7 ≤ degree i
  L : I → List V
  count : ∀ i, (L i).length = degree i - (k i + 4)
  fresh : ∀ i v, v ∈ L i → ¬ Used D v
  apart : ∀ i v, v ∈ L i → ∀ j, v ≠ r.d j
  separate : ∀ i j v, v ∈ L i → v ∈ L j → i = j
  distinct : ∀ i, (L i).Nodup

namespace Collar
variable (s : Collar D F I)

def Full := ∀ a b, rim D a b →
  ∃ i, (a = s.a i ∧ b = s.b i) ∨ (a = s.b i ∧ b = s.a i)

theorem positive (i : I) : s.L i ≠ [] := by
  intro h
  have hc := s.count i
  rw [h,List.length_nil] at hc
  have := s.short i
  have := s.high i
  omega

variable [Fintype F]

def gaps (h : s.r.Done univ E) : Gaps E I where
  old := {v | Used D v}
  a := s.a
  b := s.b
  x i := s.r.d (s.f i)
  y i := s.r.d (s.g i)
  k i := s.k i + 2
  p i := Classical.choice (s.r.ridge (s.p i) h (mem_univ _) (mem_univ _) (s.left i) (s.right i))
  left i := (s.p i).existing.1
  right i := (s.p i).existing.2.1
  tips i := ⟨s.r.fresh _,s.r.fresh _⟩
  once := s.once
  L := s.L
  fresh i v hv := by
    refine ⟨?_,s.fresh i v hv⟩
    rw [h.used]
    rintro (ho|⟨j,_,hj⟩)
    · exact s.fresh i v hv ho
    exact s.apart i v hv j hj
  separate := s.separate
  distinct := s.distinct
  positive := s.positive
  long i := by
    have := s.count i
    have := s.high i
    omega

def cells (i : I) :=
  pieces (s.a i) (s.b i) (s.r.d (s.f i)) (s.r.d (s.g i)) (s.L i)

structure Done (E : Ball.Complex V) : Prop where
  oriented : OrientedConstruction E
  long : LongConstruction E
  sub : D.blocks ⊆ E.blocks
  blocks : ∀ t ∈ E.blocks, t ∈ D.blocks ∨
    (∃ j, Set.range t = s.r.cap j) ∨ ∃ i, Set.range t ∈ s.cells i
  has : ∀ j, ∃ t ∈ E.blocks, Set.range t = s.r.cap j
  used : ∀ v, Used E v ↔ Used D v ∨ (∃ j, v = s.r.d j) ∨ ∃ i, v ∈ s.L i
  filled : ∀ i, inner E (s.a i) (s.b i) ∧ valence E (s.a i) (s.b i) = s.degree i

  trace : Added (fun a b n => ∃ i, a = s.a i ∧ b = s.b i ∧ n = s.degree i) D E

variable [Fintype V] [Fintype I]

theorem finish (h : OrientedConstruction D) (sh : LongConstruction D) :
    ∃ E, s.Done E := by
  obtain ⟨G,hG⟩ := s.r.finish h sh univ
  obtain ⟨E,hE⟩ := (s.gaps hG).finish hG.oriented hG.long univ
  refine ⟨E,hE.oriented,hE.long,Subset.trans hG.sub hE.sub,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases hE.blocks _ ht with ht|⟨j,_,hj⟩
    · rcases hG.blocks _ ht with ht|⟨j,_,hj⟩
      · exact Or.inl ht
      exact Or.inr (Or.inl ⟨j,hj⟩)
    exact Or.inr (Or.inr ⟨j,hj⟩)
  · intro j
    obtain ⟨t,ht,he⟩ := hG.has j (mem_univ _)
    exact ⟨t,hE.sub ht,he⟩
  · intro v
    rw [hE.used,hG.used]
    simp only [mem_univ,true_and,or_assoc]
    rfl
  · intro i
    obtain ⟨hx,hv⟩ := hE.filled i (mem_univ _)
    refine ⟨hx,hv.trans ?_⟩
    change s.k i + 2 + (s.L i).length + 2 = s.degree i
    have := s.count i
    have := s.short i
    have := s.high i
    omega

  · refine Added.join (hG.trace.mono (fun _ _ _ e => e.elim)) hE.trace ?_
    rintro a b n ⟨i,ha,hb,hn⟩
    refine ⟨i,ha,hb,hn.trans ?_⟩
    change s.k i + 2 + (s.L i).length + 2 = s.degree i
    have := s.count i
    have := s.short i
    have := s.high i
    omega

end Collar
end CFMP7.Combinatorics
