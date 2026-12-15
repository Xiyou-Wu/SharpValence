import Lean_Code.Foundations.Combinatorics.InitialBall
import Lean_Code.Foundations.Combinatorics.CapBody
import Lean_Code.Foundations.Combinatorics.Seal
import Lean_Code.Foundations.Combinatorics.Periphery

/-! R1 §1. A fixed ambient vertex type may contain unused vertices during
the shelling. The resulting level is a genuine qualified ball once every
vertex occurs and orientation and final degree are checked. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V}

inductive Construction {V : Type} : Ball.Complex V → Prop
  | single {D : Ball.Complex V} {t : Tet V} (hb : D.blocks = {t}) : Construction D
  | cap {D E : Ball.Complex V} {t : Tet V} {a b c d : V} (prev : Construction D)
      (hf : outer D a b c) (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
      (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) : Construction E
  | hinge {D E : Ball.Complex V} {t : Tet V} {k : ℕ} (prev : Construction D)
      (c : Hinge.Chain t k)
      (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
      (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
        ∃ i, Set.range s = Set.range (c.seg i))
      (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
      (hb : E.blocks = insert t D.blocks) : Construction E

namespace Construction

theorem shellable (h : Construction D) : Shellable D := by
  induction h with
  | single hb => exact .single hb
  | cap _ hf fresh hb hr ih => exact .cap ih hf fresh hb hr
  | hinge _ c chain allSeg fresh hb ih => exact c.shell chain allSeg fresh hb ih

theorem find_cap {a b c d : V} {t : Tet V} (hf : outer D a b c)
    (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (hr : Set.range t = {a,b,c,d}) :
    ∃ (C : Cap V) (s : Tet V), s ∈ D.blocks ∧ C.b = d ∧ (C.s : Set V) = {a,b,c} ∧
      Set.range s = insert C.a (C.s : Set V) ∧ Set.range t = insert C.b (C.s : Set V) := by
  obtain ⟨⟨ab,ac,bc,_⟩,s,⟨hs,⟨sa,sb⟩,sc⟩,_⟩ := hf
  let S : Finset V := {a,b,c}
  have hS : S.card = 3 := by simp [S,ab,ac,bc]
  let T := univ.image s
  have hT : T.card = 4 := by simp [T,card_image_of_injective _ (D.simple s hs)]
  have he : (T : Set V) = Set.range s := by ext; simp [T]
  have sub : S ⊆ T := by
    intro x hx
    change x ∈ (T : Set V)
    rw [he]
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption

  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0 < (T \ S).card by rw [card_sdiff_of_subset sub,hS,hT]; decide)
  obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
  have hd : d ∉ T := by
    change d ∉ (T : Set V)
    rw [he]
    exact fresh s hs
  have e : insert x S = T := eq_of_subset_of_card_le (insert_subset xt sub)
    (by rw [card_insert_of_notMem xs,hS,hT])
  let C : Cap V := ⟨S,hS,x,d,xs,fun h => hd (sub h),fun h => hd (h ▸ xt)⟩
  refine ⟨C,s,hs,rfl,?_,?_,?_⟩
  · simp [C,S]
  · change Set.range s = insert x (S : Set V)
    rw [← he,← e,coe_insert]
  · rw [hr]
    simp only [C,S,coe_insert,coe_singleton]
    ext u
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

variable [Fintype V]

theorem ball (h : Construction D) :
    Nonempty (↥(body D) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) := by
  induction h with
  | single hb => exact Initial.single hb
  | cap _ hf fresh hb hr ih =>
    obtain ⟨C,s,hs,he,hS,h1,h2⟩ := find_cap hf fresh hr
    exact C.preserves_ball hS hf hs h1 (by rw [he]; exact fresh) hb h2 ih
  | hinge _ c chain allSeg fresh hb ih => exact c.preserves_ball chain allSeg fresh hb ih

theorem qualified (h : Construction D) (used : ∀ x, Used D x)
    (orient : ∀ t ∈ D.blocks, ∀ s ∈ D.blocks, t ≠ s →
      ∀ x y z, oriented t x y z → ¬oriented s x y z)
    (seven : ∀ x y, inner D x y → 7 ≤ valence D x y) : Qualified D :=
  ⟨h.ball,fun x => h.shellable.boundary x (used x),orient,seven⟩

end Construction
end CFMP7.Combinatorics

