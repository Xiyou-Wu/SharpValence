import Lean_Code.Proofs.Quant.CycleEnergy 
import Lean_Code.Proofs.Hessian.CycleStart

/-! R2 §8. The cyclic pair of radial lists on the actual tower. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} {D : Size}

structure Frame (w : Tower Q) (D : Size) where
  belt : Belt (w.stage 0).ball (w.start.ang.side false) (w.start.ang.side true) D.val
  rays : Root D → Ray (w.stage 0).ball
  placed : (root D).Realizes rays
  center : ∀ s j, (rays (s,j)).c = w.start.ang.side s
  spoke : ∀ s j, (rays (s,j)).d = belt.p j.val

namespace Frame
variable (fr : Frame w D)
def r : ∀ n, X D n → Ray (w.stage n).ball :=
  Nat.rec fr.rays (fun n old => Program.draw (w.track n) (p D n) old)

theorem realizes (n : ℕ) : (p D n).Realizes (fr.r n) := by
  induction n with
  | zero => exact fr.placed
  | succ n ih => exact Program.advance (w.track n) ih

theorem disjoint (n : ℕ) (x y : (p D n).Ticket)
    (he : (fr.r (n+1) x).d = (fr.r (n+1) y).d) :
    (p D (n+1)).flow x = (p D (n+1)).flow y := by
  change (Program.draw (w.track n) (p D n) (fr.r n) _).d = (Program.draw (w.track n) (p D n) (fr.r n) _).d at he
  rw [Program.draw_second _ (fr.realizes n),Program.draw_second _ (fr.realizes n)] at he
  exact Program.new_disjoint (x := x) (y := y) _ (fr.realizes n) he


structure Placement (fr : Frame w D) (V : Type) where
  code : ∀ n, (w.stage n).V ↪ V
  keep : ∀ n i, code (n+1) ((w.step n).inc i) = code n i

def place (a : w.Address V) : Placement fr V := ⟨a.code,a.keep⟩

namespace Placement
variable {fr : Frame w D} (a : Placement fr V)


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

def src (n) (x : X D n) := a.code n ((fr.r n x).endAt ((p D n).dir x))
def dst (n) (x : X D n) := a.code n ((fr.r n x).endAt (!(p D n).dir x))

theorem c (n) (y : (p D n).Ticket) : a.code (n+1) (fr.r (n+1) y).c =
    a.code n ((fr.r n y.parent).endAt y.role) := by
  change a.code (n+1) (Program.draw (w.track n) (p D n) (fr.r n) y).c = _
  rw [Program.draw_first _ (fr.realizes n),a.keep]

theorem d (n) (y : (p D n).Ticket) : (fr.r (n+1) y).d =
    (w.track n).pt (fr.r n y.parent) y.slot :=
  Program.draw_second _ (fr.realizes n) y

theorem leaf (n) (y : (p D n).Ticket) :
    a.code (n+1) (fr.r (n+1) y).d ∈ a.G n := by
  refine mem_sdiff.mpr ⟨a.mem.mpr ⟨_,rfl⟩,?_⟩
  intro h
  obtain ⟨i,he⟩ := a.mem.mp h
  rw [←a.keep n i,d] at he
  exact (w.track n).fresh _ _ (Program.limit (fr.realizes n) y)
    ⟨i,(a.code _).injective he⟩

theorem segment (n) (y : (p D n).Ticket) (hy : y.role = (p D n).dir y.parent) :
    a.src (n+1) y = a.src n y.parent ∧ a.dst (n+1) y.flip = a.dst n y.parent ∧
    a.src (n+1) y.flip = a.dst (n+1) y ∧ a.dst (n+1) y = a.code (n+1) (fr.r (n+1) y).d := by
  have hf : (p D (n+1)).dir y = false := by
    change ((p D n).dir y.parent ^^ y.role) = false
    rw [hy]; simp
  have hg : (p D (n+1)).dir y.flip = true := by
    change ((p D n).dir y.parent ^^ (!y.role)) = true
    rw [hy]; cases (p D n).dir y.parent <;> rfl
  simp only [src,dst,hf,hg,Bool.not_false,Bool.not_true]
  change a.code _ (fr.r (n+1) y).c = _ ∧ a.code _ (fr.r (n+1) y.flip).c = _ ∧
    a.code _ (fr.r (n+1) y.flip).d = a.code _ (fr.r (n+1) y).d ∧ _ = _
  rw [a.c n y,a.c n y.flip,d n y,d n y.flip]
  simp [Program.Ticket.flip,hy]
  exact d n y

def flow : Flow V where
  X := X D
  finite := finiteX D
  G := a.G
  apart := a.apart
  src := a.src
  dst := a.dst
  parent n := fun y : (p D n).Ticket => y.parent
  first n := fun y : (p D n).Ticket => y.role = (p D n).dir y.parent
  twin n := fun y : (p D n).Ticket => y.flip
  inv n := by
    intro y
    change (p D n).Ticket at y
    change y.flip.flip = y
    simp [Program.Ticket.flip]
  flips n := by
    intro y
    change (p D n).Ticket at y
    change (!y.role) = (p D n).dir y.parent ↔ y.role ≠ (p D n).dir y.parent
    cases y.role <;> cases (p D n).dir y.parent <;> decide
  old _ _ := rfl
  start n y hy := (a.segment n y hy).1
  stop n y hy := (a.segment n y hy).2.1
  mid n y hy := (a.segment n y hy).2.2.1
  new n y hy := by
    rw [(a.segment n y hy).2.2.2]
    exact a.leaf n y
  share := share D
  pos := share_nonneg D
  equal := share_flip D
  norm n x := by
    rw [←share_first D n x]
    exact sum_congr rfl fun y _ => by congr 1

theorem good (k : Option ℕ) : a.flow.Good (weight D k) 0 :=
  ⟨weight_nonneg D _,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩

theorem rim (n) (x : X D n) : ∃ i j, Ball.rim (w.stage n).ball i j ∧
    a.flow.src n x = a.code n i ∧ a.flow.dst n x = a.code n j := by
  refine ⟨_,_,?_,rfl,rfl⟩
  have h := (fr.r n x).faces false
  change Ball.rim _ ((fr.r n x).endAt ((p D n).dir x)) ((fr.r n x).endAt (!(p D n).dir x))
  cases (p D n).dir x
  · exact ⟨_,h⟩
  exact ⟨_,Roof.outer_reorder h (Set.insert_comm ..) h.1.1.symm h.1.2.2.1 h.1.2.1⟩


end Placement
end Frame
end CFMPA.Quant.Physical.Cycle
