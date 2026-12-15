import Lean_Code.Proofs.Cover.Positions

/-! R2 ch:real and ch:products. On a given layer the active vertices
partition according to their virtual center-child position. This grouping
works simultaneously for all propagated colors. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

namespace Address
variable (a : Address w V)

def site (n) (x : (p n).Ticket) := a.code (n+1) (w.r (n+1) x).d

theorem same_site (n) (x y : (p n).Ticket) (hx : x.role = false) (hy : y.role = false)
    (h : a.site n x = a.site n y) : position n x = position n y := by
  have he := (a.code (n+1)).injective h
  have hpt := he
  rw [d,d] at hpt
  have hc : (w.r n x.parent).c = (w.r n y.parent).c := by
    by_cases hn : (w.r n x.parent).edge = (w.r n y.parent).edge
    · exact congrArg Ray.c ((w.realizes n).edge _ _ hn).1
    obtain ⟨u,v,hi,hj,ht⟩ := ((w.track n).collision _ _ _ _
      (Program.limit (w.realizes n) x) (Program.limit (w.realizes n) y) hpt).resolve_left hn
    exact (Program.shared (w.realizes n) hn hi hj ht).2
  have H : (w.r (n+1) x).edge = (w.r (n+1) y).edge := by
    have e : (w.r (n+1) x).c = (w.r (n+1) y).c := by
      apply (a.code (n+1)).injective
      rw [a.c,a.c,hx,hy]
      exact congrArg _ hc
    rw [Ray.edge,Ray.edge,e,he]
  exact (position_eq n x y).mpr ((w.realizes (n+1)).edge _ _ H).2.1

def pieces (n) (c : Position n) :=
  letI : Fintype (p n).Ticket := finiteX (n+1)
  (univ.filter fun x : (p n).Ticket => x.role = false ∧ position n x = c).image (a.site n)

theorem mem_pieces {n} {c : Position n} {v} : v ∈ a.pieces n c ↔
    ∃ x : (p n).Ticket, x.role = false ∧ position n x = c ∧ a.site n x = v := by
  simp [pieces,and_assoc]

theorem pieces_unique {n} {c d : Position n} {v} (h : v ∈ a.pieces n c)
    (g : v ∈ a.pieces n d) : c = d := by
  obtain ⟨x,hx,rfl,rfl⟩ := a.mem_pieces.mp h
  obtain ⟨y,hy,rfl,he⟩ := a.mem_pieces.mp g
  exact a.same_site n x y hx hy he.symm

theorem pieces_disjoint (n) : (Set.univ : Set (Position n)).PairwiseDisjoint (a.pieces n) :=
  fun _ _ _ _ h => disjoint_left.mpr fun _ hv hw => h (a.pieces_unique hv hw)

theorem pieces_sub (n) (c : Position n) : a.pieces n c ⊆ a.G n := by
  intro v hv
  obtain ⟨x,_,_,rfl⟩ := a.mem_pieces.mp hv
  exact a.leaf n x

theorem partition {k : ℕ} {f : a.flow.Mass} (h : a.flow.Good f k)
    {n} (hn : k ≤ n) (c : Position n) :
    ∑ v ∈ a.pieces n c, a.flow.b f v = group n (f (n+1)) c := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  calc
    _ = ∑ v ∈ a.pieces n c, ∑ x : (p n).Ticket,
        if x.role = false ∧ a.site n x = v then f (n+1) x else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [a.flow.layer_eq f (a.pieces_sub n c hv)]
      exact a.at_center h n hn v
    _ = _ := by
      rw [sum_comm]
      unfold group
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x.role = false
      · have hmem : a.site n x ∈ a.pieces n c ↔ position n x = c :=
          ⟨fun hm => a.pieces_unique (a.mem_pieces.mpr ⟨x,hx,rfl,rfl⟩) hm,
           fun e => a.mem_pieces.mpr ⟨x,hx,e,rfl⟩⟩
        simp [hx,hmem]
      simp [hx]

theorem group_sum (k : Option ℕ) (n) (c : Position n) :
    ∑ v ∈ a.pieces n c, a.flow.b (weight k) v = group n (weight k (n+1)) c :=
  a.partition (a.good k) (Nat.zero_le _) c

theorem complete {k : ℕ} {f : a.flow.Mass} (h : a.flow.Good f k)
    {n} (hn : k ≤ n) {v} (hv : v ∈ a.G n) (he : a.flow.b f v ≠ 0) :
    ∃! c, v ∈ a.pieces n c := by
  rw [a.flow.layer_eq _ hv,a.at_center h n hn] at he
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero he
  split at hx
  next e =>
    have H := (a.mem_pieces (c := position n x)).mpr ⟨x,e.1,rfl,e.2⟩
    exact ⟨_,H,fun _ h => a.pieces_unique h H⟩
  exact (hx rfl).elim

theorem product {k l : ℕ} {f g : a.flow.Mass} (hf : a.flow.Good f k) (hg : a.flow.Good g l)
    {n} (hn : k ≤ n) (hm : l ≤ n) :
    ∑ v ∈ a.G n, a.flow.b f v * a.flow.b g v ≤
      ∑ c, group n (f (n+1)) c * group n (g (n+1)) c := by
  let S := univ.biUnion (a.pieces n)
  have incl : S ⊆ a.G n := by
    intro v hv
    obtain ⟨c,_,hv⟩ := mem_biUnion.mp hv
    exact a.pieces_sub n c hv
  calc
    _ = ∑ v ∈ S, a.flow.b f v * a.flow.b g v := by
      symm
      refine sum_subset incl fun v hv hs => ?_
      by_cases h : a.flow.b f v = 0
      · rw [h,zero_mul]
      obtain ⟨c,hc,_⟩ := a.complete hf hn hv h
      exact (hs (mem_biUnion.mpr ⟨c,mem_univ _,hc⟩)).elim
    _ ≤ _ := by
      unfold S
      rw [sum_biUnion (by simpa using a.pieces_disjoint n)]
      refine sum_le_sum fun c _ => ?_
      rw [←a.partition hf hn c,←a.partition hg hm c,sum_mul]
      refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hf.nonneg _)
      exact single_le_sum (fun x _ => hg.nonneg x) hv

end Address
end CFMPA.Quant.Physical.Tower
