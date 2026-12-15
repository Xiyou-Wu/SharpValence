import Lean_Code.Proofs.Quant.CycleFrame 
import Lean_Code.Proofs.Hessian.CycleStart

/-! R2 §8. The cyclic pair of radial lists on the actual tower. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle.Frame
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} {D : Size}

namespace Placement
variable {fr : Frame w D} (a : Placement fr V)



theorem at_center {l : ℕ} {u : a.flow.Mass} (h : a.flow.Good u l)
    (n) (hn : l ≤ n) (v : V) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    a.flow.atLayer u n v = ∑ y : (p D n).Ticket,
      if y.role = false ∧ a.code (n+1) (fr.r (n+1) y).d = v then u (n+1) y else 0 := by
  let f (y : (p D n).Ticket) := if y.role = false ∧ a.code (n+1) (fr.r (n+1) y).d = v
    then u (n+1) y else 0
  letI : ∀ i, Fintype (a.flow.X i) := a.flow.finite
  change _ = ∑ y : a.flow.X (n+1), f y
  rw [a.flow.split_sum n,Flow.atLayer]
  refine sum_congr rfl fun y hy => ?_
  change (p D n).Ticket at y
  have eq := (a.segment n y (mem_filter.mp hy).2).2.2.2
  have he : u (n+1) y.flip = u (n+1) y := h.twin hn y
  have hd : (fr.r (n+1) y.flip).d = (fr.r (n+1) y).d := by rw [d,d];rfl
  change (if a.dst (n+1) y = v then u (n+1) y else 0) = f y + f y.flip
  unfold f
  rw [he,eq,hd]
  cases e : y.role <;> simp [Program.Ticket.flip,e]

theorem center (k : Option ℕ) (n) (v : V) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    a.flow.atLayer (weight D k) n v = ∑ y : (p D n).Ticket,
      if y.role = false ∧ a.code (n+1) (fr.r (n+1) y).d = v then weight D k (n+1) y else 0 :=
  a.at_center (a.good k) n (Nat.zero_le _) v

theorem served {k : Option ℕ} {v : V} (h : a.flow.b (weight D k) v ≠ 0) :
    ∃ n, v ∈ a.G n ∧ ∃ y : (p D n).Ticket, y.role = false ∧
      a.code (n+1) (fr.r (n+1) y).d = v ∧ (p D (n+1)).flow y = k := by
  by_cases hv : ∃ n, v ∈ a.G n
  · obtain ⟨n,hv⟩ := hv
    refine ⟨n,hv,?_⟩
    rw [a.flow.layer_eq _ hv,a.center] at h
    obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero h
    split at hy
    next h => exact ⟨y,h.1,h.2,weight_only D _ (n+1) _ hy⟩
    exact (hy rfl).elim
  exact (h (dif_neg hv)).elim

theorem unique {i j : Option ℕ} {v : V}
    (hi : a.flow.b (weight D i) v ≠ 0) (hj : a.flow.b (weight D j) v ≠ 0) : i = j := by
  obtain ⟨n,hv,x,_,hx,he⟩ := a.served hi
  obtain ⟨m,hw,y,_,hy,hf⟩ := a.served hj
  have e : m = n := by
    by_contra h
    exact disjoint_left.mp (a.apart _ _ h) hw hv
  subst m
  exact he.symm.trans ((fr.disjoint n x y ((a.code _).injective (hx.trans hy.symm))).trans hf)

theorem disjoint {i j : Option ℕ} (h : i ≠ j) :
    Disjoint (Function.support (a.flow.b (weight D i))) (Function.support (a.flow.b (weight D j))) :=
  Set.disjoint_left.mpr fun _ hv hw => h (a.unique hv hw)

theorem old_zero {l : ℕ} (u : a.flow.Mass) {v : V}
    (hv : v ∈ a.level l) : a.flow.after l u v = 0 := by
  unfold Flow.after
  split
  · rfl
  next hn =>
    unfold Flow.b
    split
    next hh =>
      have hi : hh.choose < l := by
        by_contra! e
        exact (mem_sdiff.mp hh.choose_spec).2 (a.mono e hv)
      exact (hn (mem_biUnion.mpr ⟨_,mem_range.mpr hi,hh.choose_spec⟩)).elim
    rfl



def site (n) (x : (p D n).Ticket) := a.code (n+1) (fr.r (n+1) x).d

theorem same_site (n) (x y : (p D n).Ticket) (hx : x.role = false) (hy : y.role = false)
    (h : a.site n x = a.site n y) : position D n x = position D n y := by
  have he := (a.code (n+1)).injective h
  have hpt := he
  rw [d,d] at hpt
  have hc : (fr.r n x.parent).c = (fr.r n y.parent).c := by
    by_cases hn : (fr.r n x.parent).edge = (fr.r n y.parent).edge
    · exact congrArg Ray.c ((fr.realizes n).edge _ _ hn).1
    obtain ⟨u,v,hi,hj,ht⟩ := ((w.track n).collision _ _ _ _
      (Program.limit (fr.realizes n) x) (Program.limit (fr.realizes n) y) hpt).resolve_left hn
    exact (Program.shared (fr.realizes n) hn hi hj ht).2
  have H : (fr.r (n+1) x).edge = (fr.r (n+1) y).edge := by
    have e : (fr.r (n+1) x).c = (fr.r (n+1) y).c := by
      apply (a.code (n+1)).injective
      rw [a.c,a.c,hx,hy]
      exact congrArg _ hc
    rw [Ray.edge,Ray.edge,e,he]
  exact (position_eq n x y).mpr ((fr.realizes (n+1)).edge _ _ H).2.1

def pieces (n) (c : Position D n) :=
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  (univ.filter fun x : (p D n).Ticket => x.role = false ∧ position D n x = c).image (a.site n)

theorem mem_pieces {n} {c : Position D n} {v} : v ∈ a.pieces n c ↔
    ∃ x : (p D n).Ticket, x.role = false ∧ position D n x = c ∧ a.site n x = v := by
  simp [pieces,and_assoc]

theorem pieces_unique {n} {c d : Position D n} {v} (h : v ∈ a.pieces n c)
    (g : v ∈ a.pieces n d) : c = d := by
  obtain ⟨x,hx,rfl,rfl⟩ := a.mem_pieces.mp h
  obtain ⟨y,hy,rfl,he⟩ := a.mem_pieces.mp g
  exact a.same_site n x y hx hy he.symm

theorem pieces_disjoint (n) : (Set.univ : Set (Position D n)).PairwiseDisjoint (a.pieces n) :=
  fun _ _ _ _ h => disjoint_left.mpr fun _ hv hw => h (a.pieces_unique hv hw)

theorem pieces_sub (n) (c : Position D n) : a.pieces n c ⊆ a.G n := by
  intro v hv
  obtain ⟨x,_,_,rfl⟩ := a.mem_pieces.mp hv
  exact a.leaf n x

theorem partition {k : ℕ} {f : a.flow.Mass} (h : a.flow.Good f k)
    {n} (hn : k ≤ n) (c : Position D n) :
    ∑ v ∈ a.pieces n c, a.flow.b f v = group D n (f (n+1)) c := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  calc
    _ = ∑ v ∈ a.pieces n c, ∑ x : (p D n).Ticket,
        if x.role = false ∧ a.site n x = v then f (n+1) x else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [a.flow.layer_eq f (a.pieces_sub n c hv)]
      exact a.at_center h n hn v
    _ = _ := by
      rw [sum_comm]
      unfold group
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x.role = false
      · have hmem : a.site n x ∈ a.pieces n c ↔ position D n x = c :=
          ⟨fun hm => a.pieces_unique (a.mem_pieces.mpr ⟨x,hx,rfl,rfl⟩) hm,
           fun e => a.mem_pieces.mpr ⟨x,hx,e,rfl⟩⟩
        simp [hx,hmem]
      simp [hx]

theorem group_sum (k : Option ℕ) (n) (c : Position D n) :
    ∑ v ∈ a.pieces n c, a.flow.b (weight D k) v = group D n (weight D k (n+1)) c :=
  a.partition (a.good k) (Nat.zero_le _) c

theorem complete {k : ℕ} {f : a.flow.Mass} (h : a.flow.Good f k)
    {n} (hn : k ≤ n) {v} (hv : v ∈ a.G n) (he : a.flow.b f v ≠ 0) :
    ∃! c, v ∈ a.pieces n c := by
  rw [a.flow.layer_eq _ hv,a.at_center h n hn] at he
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero he
  split at hx
  next e =>
    have H := (a.mem_pieces (c := position D n x)).mpr ⟨x,e.1,rfl,e.2⟩
    exact ⟨_,H,fun _ h => a.pieces_unique h H⟩
  exact (hx rfl).elim

theorem product {k l : ℕ} {f g : a.flow.Mass} (hf : a.flow.Good f k) (hg : a.flow.Good g l)
    {n} (hn : k ≤ n) (hm : l ≤ n) :
    ∑ v ∈ a.G n, a.flow.b f v * a.flow.b g v ≤
      ∑ c, group D n (f (n+1)) c * group D n (g (n+1)) c := by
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


end Placement
end CFMPA.Quant.Physical.Cycle.Frame
