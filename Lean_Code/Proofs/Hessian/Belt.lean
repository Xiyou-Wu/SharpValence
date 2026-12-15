import Lean_Code.Proofs.Quant.Begin
import Lean_Code.Foundations.Combinatorics.SeedStar
import Lean_Code.Foundations.Winding.EdgeConnected

/-! A cyclic numbering of the initial equator at an arbitrary marked block.
The fact that there is only one cycle uses the topological ball condition. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Equiv Function StarBlock
open scoped Classical

variable {V : Type} {D : Ball.Complex V} {a b : V}

def nxt (d i : ℕ) := if i+1 = d then 0 else i+1

structure Belt (D : Ball.Complex V) (a b : V) (d : ℕ) where
  large : 7 ≤ d
  p : ℕ → V
  faces : ∀ i, face D a b (p i)
  inj : ∀ i j, i < d → j < d → p i = p j → i = j
  belt : ∀ i, i < d → ∃ t ∈ D.blocks, Set.range t = {a,b,p i,p (nxt d i)}

variable [Fintype V]

theorem cyclic_belt (ok : Qualified D) (inside : inner D a b) (t : Tet V) (ht : t ∈ D.blocks)
    (pair : contains t a b) :
    ∃ r : Belt D a b (valence D a b), r.p 0 ∈ Set.range t ∧ r.p 1 ∈ Set.range t := by
  let L := ↥(link D a b)
  let T := StarBlock D a b
  let ne := inside.1
  have hc : Fintype.card T = Fintype.card L := by
    simp only [L,T,StarBlock,Fintype.card_coe,inner_link_card ok inside]
    rfl
  let left : T ≃ L := Equiv.ofBijective (plus ne)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨plus_inj ok ne,hc⟩)
  let right : T ≃ L := Equiv.ofBijective (minus ne)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨minus_inj ok ne,hc⟩)
  let σ : Perm L := left.symm.trans right
  have hσ (u : T) : σ (left u) = right u := by simp [σ]
  let root : T := ⟨t,Finset.mem_filter.mpr ⟨ht,pair⟩⟩
  let z := left root
  have trans (w : L) : σ.SameCycle z w := by
    let P (v : V) := ∃ i : L, i.val = v ∧ σ.SameCycle z i
    suffices h : P w.val by
      obtain ⟨j,hj,h⟩ := h
      rwa [show w = j from Subtype.ext hj.symm]
    refine Winding.Puncture.connected ok (mem_link.mp z.property) (mem_link.mp w.property)
      P ⟨z,rfl,.rfl⟩ ?_
    intro u hu hi i him hix hiy j hjm hjx hjy hp
    let s : T := ⟨u,Finset.mem_filter.mpr ⟨hu,hi⟩⟩
    obtain ⟨ii,rfl,hii⟩ := hp
    let jj : L := ⟨j,mem_link.mpr ⟨ne,hjx.symm,hjy.symm,u,hu,hi,hjm⟩⟩
    have eq : σ.SameCycle z (right s) ↔ σ.SameCycle z (left s) := by
      rw [← hσ,Perm.sameCycle_apply_right]
    have h1 : σ.SameCycle z (left s) := by
      rcases (show left s = ii ∨ right s = ii from s.split ne ii him) with hh|hh
      · rwa [hh]
      exact eq.mp (hh.symm ▸ hii)
    refine ⟨jj,rfl,?_⟩
    rcases (show left s = jj ∨ right s = jj from s.split ne jj hjm) with hh|hh
    · rwa [← hh]
    rw [← hh]
    exact eq.mpr h1
  let d := minimalPeriod σ z
  have dp : 0 < d := by
    apply IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ)
    change (⇑σ)^[orderOf σ] z = z
    rw [← Perm.coe_pow,pow_orderOf_eq_one]; rfl
  let path (i : ℕ) := (⇑σ)^[i] z
  let enc : Fin d → L := fun i => path i.val
  have inj (i j : ℕ) (hi : i < d) (hj : j < d) (h : path i = path j) : i = j :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  have bij : Bijective enc := by
    refine ⟨fun i j h => Fin.ext (inj i j i.isLt j.isLt h),?_⟩
    intro w
    obtain ⟨i,hi⟩ := (trans w).exists_nat_pow_eq
    rw [Perm.coe_pow] at hi
    exact ⟨⟨i % d,Nat.mod_lt _ dp⟩,iterate_mod_minimalPeriod_eq.trans hi⟩
  have de : d = valence D a b := by
    have h := (Fintype.bijective_iff_injective_and_card _).mp bij |>.2
    simpa only [Fintype.card_fin,L,Fintype.card_coe,inner_link_card ok inside] using h
  rw [← de]
  have next (i : ℕ) : path (nxt d i) = σ (path i) := by
    have hs : path (i+1) = σ (path i) := iterate_succ_apply' σ i z
    rw [← hs]
    unfold nxt
    split
    · next he =>
        rw [he]
        exact iterate_minimalPeriod.symm
    rfl
  have supp (s : T) : Set.range s.val = {a,b,(left s).val,(right s).val} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨k,rfl⟩ := (perm ne s).surjective i
      fin_cases k
      · exact .inl (s.ends ne).2.1
      · exact .inr (.inl (s.ends ne).2.2)
      · exact .inr (.inr (.inl rfl))
      exact .inr (.inr (.inr rfl))
    rintro (rfl|rfl|rfl|h)
    · exact s.inc.1
    · exact s.inc.2
    · exact ⟨_,rfl⟩
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨_,rfl⟩
  have hd : 7 ≤ d := de.symm ▸ ok.2.2.2 a b inside
  refine ⟨⟨hd,fun i => (path i).val,fun i => mem_link.mp (path i).property,
    fun i j hi hj h => inj i j hi hj (Subtype.ext h),?_⟩,⟨_,rfl⟩,?_⟩
  · intro i _
    obtain ⟨s,hs⟩ := left.surjective (path i)
    exact ⟨s.val,s.mem,by dsimp only; rw [next,← hs,hσ,supp]⟩
  · change (path 1).val ∈ Set.range t
    rw [show path 1 = right root from hσ root]
    exact ⟨_,rfl⟩

end CFMPA.Quant.Physical
