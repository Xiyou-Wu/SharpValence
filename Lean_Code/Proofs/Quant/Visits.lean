import Lean_Code.Proofs.Quant.Choices

/-! R2 §5. Preservation of endpoints and expected numbers of visits. -/
noncomputable section
namespace CFMPA.Quant.Physical.Law
open CFMPA.Cover Finset
open scoped Classical
attribute [local instance] Flow.finite

variable {V : Type} (P : Flow V)

def connects (n) : V → List (P.X n) → V → Prop
  | u, [], v => u = v
  | u, x::xs, v => u = P.src n x ∧ connects n (P.dst n x) xs v

theorem step (n) {u v} {xs : List (P.X n)} (hx : connects P n u xs v)
    {q} (hq : q ∈ expand P n xs) :
    0 ≤ q.1 ∧ connects P (n+1) u q.2 v ∧ q.2.length = 2 * xs.length := by
  induction xs generalizing u q with
  | nil =>
    simp only [expand,List.mem_singleton] at hq
    subst q
    exact ⟨zero_le_one,hx,rfl⟩
  | cons x xs ih =>
    rw [expand,List.mem_flatMap] at hq
    obtain ⟨y,hy,hq⟩ := hq
    simp only [choices,Flow.fronts,Finset.mem_toList,mem_filter,mem_univ,true_and] at hy
    obtain ⟨hy,rfl⟩ := hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    obtain ⟨he,hx⟩ := hx
    obtain ⟨hn,hc,hl⟩ := ih hx hs
    refine ⟨mul_nonneg (P.pos n _) hn,?_,?_⟩
    · simp only [connects,he,P.start n y hy,P.mid n y hy,P.stop n y hy,true_and,hc]
    simp [hl,Nat.mul_add]

variable (w : P.Mass)

theorem walks (n) {q} (hq : q ∈ law P w n) :
    0 ≤ q.1 ∧ q.2.length = 2^n ∧
    ∃ x, 0 < w 0 x ∧ connects P n (P.src 0 x) q.2 (P.dst 0 x) := by
  induction n with
  | zero =>
    change q ∈ roots P w at hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    simp only [Finset.mem_toList,mem_filter,mem_univ,true_and] at hx
    exact ⟨hx.le,rfl,x,hx,rfl,rfl⟩
  | succ n ih =>
    change q ∈ refineWalks P n (law P w n) at hq
    obtain ⟨s,hs,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hs,hl,x,hx,hc⟩ := ih hs
    obtain ⟨hn,hc,he⟩ := step P n hc hp
    exact ⟨mul_nonneg hs hn,by simp [he,hl,pow_succ',id_eq],x,hx,hc⟩

def arrivals (n) (v : V) :=
  ∑ x, w n x * (if P.dst n x = v then 1 else 0)

theorem at_birth {n v} (hv : v ∈ P.G n)
    (fresh : ∀ x, P.dst n x ≠ v) : arrivals P w (n+1) v = P.b w v := by
  rw [P.layer_eq w hv,Flow.atLayer,arrivals,P.split_sum n]
  refine sum_congr rfl fun y hy => ?_
  have he := (mem_filter.mp hy).2
  simp [P.stop n y he,fresh]

theorem later (h : P.Good w 0) {n v} (hv : v ∉ P.G n) :
    arrivals P w (n+1) v = arrivals P w n v := by
  unfold arrivals
  rw [P.split_sum n,h.mean (Nat.zero_le n) (fun x => if P.dst n x = v then 1 else 0)]
  refine sum_congr rfl fun y hy => ?_
  have he := (mem_filter.mp hy).2
  have hn : P.dst (n+1) y ≠ v := fun eq => hv (eq ▸ P.new n y he)
  simp only [P.stop n y he,if_neg hn,mul_zero,zero_add,h.twin (Nat.zero_le n)]

theorem visits (h : P.Good w 0) {m n v} (hv : v ∈ P.G n)
    (fresh : ∀ x, P.dst n x ≠ v) (hm : n < m) :
    avg (law P w m) (fun xs => ((xs.map (P.dst m)).count v : ℝ)) = P.b w v := by
  simp only [count_val,expectation P w h]
  change arrivals P w m v = _
  induction m,hm using Nat.le_induction with
  | base => exact at_birth P w hv fresh
  | succ m hm ih =>
    have hn : v ∉ P.G m := fun e => disjoint_left.mp (P.apart n m (by omega)) hv e
    rw [later P w h hn,ih]

end CFMPA.Quant.Physical.Law
