import Lean_Code.Proofs.Cover.Subflow
import Lean_Code.Proofs.Quant.Share

/-! R2 §5. Realize the stochastic law on the actual directed rays
of each layer. The vertex labels can be any coherent system of injections. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}


structure Address (w : Tower Q) (V : Type) where
  code : ∀ n, (w.stage n).V ↪ V
  keep : ∀ n i, code (n+1) ((w.step n).inc i) = code n i

def nat (w : Tower Q) : Address w ℕ where
  code n := (w.stage n).code
  keep n := (w.step n).code

namespace Address
variable (a : Address w V)

def level (n) := univ.image (a.code n)

theorem mem {n} {v} : v ∈ a.level n ↔ v ∈ Set.range (a.code n) := by
  simp [level,Set.mem_range]

theorem mono : Monotone a.level := by
  apply monotone_nat_of_le_succ
  intro n v hv
  obtain ⟨i,rfl⟩ := a.mem.mp hv
  exact a.mem.mpr ⟨_,a.keep n i⟩

def G (n) := a.level (n+1) \ a.level n

theorem apart (m n) (h : m ≠ n) : Disjoint (a.G m) (a.G n) := by
  refine disjoint_left.mpr fun v hm hn => ?_
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hm
  obtain ⟨h3,h4⟩ := mem_sdiff.mp hn
  rcases h.lt_or_gt with he|he
  · exact h4 (a.mono he h1)
  exact h2 (a.mono he h3)

def src (n) (x : X n) := a.code n ((w.r n x).endAt ((p n).dir x))
def dst (n) (x : X n) := a.code n ((w.r n x).endAt (!(p n).dir x))

theorem c (n) (y : (p n).Ticket) : a.code (n+1) (w.r (n+1) y).c =
    a.code n ((w.r n y.parent).endAt y.role) := by
  change a.code (n+1) (Program.draw (w.track n) (p n) (w.r n) y).c = _
  rw [Program.draw_first _ (w.realizes n),a.keep]

theorem d (n) (y : (p n).Ticket) : (w.r (n+1) y).d =
    (w.track n).pt (w.r n y.parent) y.slot :=
  Program.draw_second _ (w.realizes n) y

theorem leaf (n) (y : (p n).Ticket) :
    a.code (n+1) (w.r (n+1) y).d ∈ a.G n := by
  refine mem_sdiff.mpr ⟨a.mem.mpr ⟨_,rfl⟩,?_⟩
  intro h
  obtain ⟨i,he⟩ := a.mem.mp h
  rw [←a.keep n i,d] at he
  exact (w.track n).fresh _ _ (Program.limit (w.realizes n) y)
    ⟨i,(a.code _).injective he⟩

theorem segment (n) (y : (p n).Ticket) (hy : y.role = (p n).dir y.parent) :
    a.src (n+1) y = a.src n y.parent ∧ a.dst (n+1) y.flip = a.dst n y.parent ∧
    a.src (n+1) y.flip = a.dst (n+1) y ∧ a.dst (n+1) y = a.code (n+1) (w.r (n+1) y).d := by
  have hf : (p (n+1)).dir y = false := by
    change ((p n).dir y.parent ^^ y.role) = false
    rw [hy]; simp
  have hg : (p (n+1)).dir y.flip = true := by
    change ((p n).dir y.parent ^^ (!y.role)) = true
    rw [hy]; cases (p n).dir y.parent <;> rfl
  simp only [src,dst,hf,hg,Bool.not_false,Bool.not_true]
  change a.code _ (w.r (n+1) y).c = _ ∧ a.code _ (w.r (n+1) y.flip).c = _ ∧
    a.code _ (w.r (n+1) y.flip).d = a.code _ (w.r (n+1) y).d ∧ _ = _
  rw [a.c n y,a.c n y.flip,d n y,d n y.flip]
  simp [Program.Ticket.flip,hy]
  exact d n y

def flow : Flow V where
  X := X
  finite := finiteX
  G := a.G
  apart := a.apart
  src := a.src
  dst := a.dst
  parent n := fun y : (p n).Ticket => y.parent
  first n := fun y : (p n).Ticket => y.role = (p n).dir y.parent
  twin n := fun y : (p n).Ticket => y.flip
  inv n := by
    intro y
    change (p n).Ticket at y
    change y.flip.flip = y
    simp [Program.Ticket.flip]
  flips n := by
    intro y
    change (p n).Ticket at y
    change (!y.role) = (p n).dir y.parent ↔ y.role ≠ (p n).dir y.parent
    cases y.role <;> cases (p n).dir y.parent <;> decide
  old _ _ := rfl
  start n y hy := (a.segment n y hy).1
  stop n y hy := (a.segment n y hy).2.1
  mid n y hy := (a.segment n y hy).2.2.1
  new n y hy := by
    rw [(a.segment n y hy).2.2.2]
    exact a.leaf n y
  share := share
  pos := share_nonneg
  equal := share_flip
  norm n x := by
    rw [←share_first n x]
    exact sum_congr rfl fun y _ => by congr 1

theorem good (k : Option ℕ) : a.flow.Good (weight k) 0 :=
  ⟨weight_nonneg _,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩

theorem rim (n) (x : X n) : ∃ i j, Ball.rim (w.stage n).ball i j ∧
    a.flow.src n x = a.code n i ∧ a.flow.dst n x = a.code n j := by
  refine ⟨_,_,?_,rfl,rfl⟩
  have h := (w.r n x).faces false
  change Ball.rim _ ((w.r n x).endAt ((p n).dir x)) ((w.r n x).endAt (!(p n).dir x))
  cases (p n).dir x
  · exact ⟨_,h⟩
  exact ⟨_,Roof.outer_reorder h (Set.insert_comm ..) h.1.1.symm h.1.2.2.1 h.1.2.1⟩

end Address
end CFMPA.Quant.Physical.Tower
