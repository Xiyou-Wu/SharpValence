import Lean_Code.Proofs.Cover.CenterFlow

/-! R2 §8, lines 1865–1867. Disjoint families on a common expansion.
The face condition includes the possibility of coincident active edges. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball
variable {V W : Type} {D : Ball.Complex V} {E : Ball.Complex W} {inc : V ↪ W}

def Apart (r s : Ray D) : Prop := r.edge ≠ s.edge ∧ ∀ u v, r.tri u ≠ s.tri v

namespace Apart
variable {r s : Ray D} (h : Apart r s) (t : Track D E inc)
include h
theorem symm : Apart s r := ⟨h.1.symm,fun u v => (h.2 v u).symm⟩

theorem point_ne {i j : ℕ} (hi : i ≤ r.last) (hj : j ≤ s.last) : t.pt r i ≠ t.pt s j := by
  intro e
  rcases t.collision r s i j hi hj e with he|⟨u,v,_,_,ht⟩
  · exact h.1 he
  exact h.2 u v ht

private theorem side_hit (b c u v : Bool) {i j : ℕ} (hi : i ≤ r.last) (hj : j ≤ s.last)
    (ht : (t.child r b i).tri u = (t.child s c j).tri v) :
    (t.child r b i).side u = t.pt s j := by
  have hm : t.pt s j ∈ (t.child r b i).tri u := by
    rw [ht,Ray.tri,t.second _ _ _ hj]; simp
  rw [Ray.tri,t.first _ _ _ hi,t.second _ _ _ hi] at hm
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  exact ((hm.resolve_left fun he => t.fresh s _ hj ⟨_,he.symm⟩).resolve_left
    (h.point_ne t hi hj).symm).symm

private theorem inner_miss (b u : Bool) {i j : ℕ} (hi : r.inner i) (hj : j ≤ s.last) :
    (t.child r b i).side u ≠ t.pt s j := by
  intro he
  rcases t.adjacent r s b i j u hi hj he with e|⟨_,_,e⟩
  · exact h.1 e
  exact h.point_ne t (r.apex_le u) hj e.symm

theorem child (b c : Bool) {i j : ℕ} (hi : i ≤ r.last) (hj : j ≤ s.last) :
    Apart (t.child r b i) (t.child s c j) := by
  constructor
  · intro he
    have hm : t.pt s j ∈ (t.child r b i).edge := by
      rw [he,Ray.edge,t.second _ _ _ hj]; simp
    rw [Ray.edge,t.first _ _ _ hi,t.second _ _ _ hi] at hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
    exact h.point_ne t hi hj (hm.resolve_left fun e => t.fresh s _ hj ⟨_,e.symm⟩).symm
  intro u v ht
  have h1 := h.side_hit t b c u v hi hj ht
  rcases t.one_inner _ _ _ _ _ _ hi hj h1 with hri|hsj
  · exact h.inner_miss t b u hri hj h1
  exact h.symm.inner_miss t c v hsj hi (h.symm.side_hit t c b v u hj hi ht.symm)

end Apart

namespace Tower
open Finset
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} (w : Tower Q)

def reseed (f : Begin (w.stage 0).ball) : Tower Q := {w with start := f}

variable {f g : Begin (w.stage 0).ball}

theorem separated (h : Apart f.ang g.ang) (n : ℕ) (x y : X n)
    (hx : (p n).flow x = none) (hy : (p n).flow y = none) :
    Apart ((w.reseed f).r n x) ((w.reseed g).r n y) := by
  induction n with
  | zero =>
    change Root at x y
    change root.flow x = none at hx
    change root.flow y = none at hy
    cases x <;> cases y <;> simp [root] at hx hy
    exact h
  | succ n ih =>
    change (p n).Ticket at x y
    exact (ih x.parent y.parent hx hy).child (w.track n) x.role y.role
      (Program.limit ((w.reseed f).realizes n) x)
      (Program.limit ((w.reseed g).realizes n) y)

namespace Address
variable {w} (a : Address w W)

def reseed (f : Begin (w.stage 0).ball) : Address (w.reseed f) W := ⟨a.code,a.keep⟩

def angular (f : Begin (w.stage 0).ball) := (a.reseed f).flow.b (weight none)

theorem angular_disjoint (h : Apart f.ang g.ang) :
    Disjoint (Function.support (a.angular f)) (Function.support (a.angular g)) := by
  refine Set.disjoint_left.mpr fun v hf hg => ?_
  obtain ⟨n,hv,x,_,hx,he⟩ := (a.reseed f).served hf
  obtain ⟨m,hw,y,_,hy,hk⟩ := (a.reseed g).served hg
  have e : m = n := by
    by_contra hn
    exact disjoint_left.mp (a.apart _ _ hn) hw hv
  subst m
  have hxy : ((w.reseed f).r (n+1) x).d = ((w.reseed g).r (n+1) y).d :=
    (a.code (n+1)).injective (hx.trans hy.symm)
  rw [d,d] at hxy
  exact (w.separated h n x.parent y.parent he hk).point_ne (w.track n)
    (Program.limit ((w.reseed f).realizes n) x)
    (Program.limit ((w.reseed g).realizes n) y) hxy

end Address
end Tower
end CFMPA.Quant.Physical

