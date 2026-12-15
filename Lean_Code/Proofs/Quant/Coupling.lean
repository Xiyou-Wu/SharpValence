import Lean_Code.Proofs.Quant.Visits

/-! R2 §5. Condition on a given initial edge. The two radial laws can
then be coupled by matching the initial ring index and independently
sampling the two walks towards this common vertex. -/
noncomputable section
namespace CFMPA.Quant.Physical.Law
open CFMPA.Cover Finset
open scoped Classical
attribute [local instance] Flow.finite

variable {V A I : Type} (P : Flow V)

def fromEdge (x : P.X 0) : ∀ n : ℕ, Dist (P.X n) :=
  Nat.rec [(1,[x])] (fun n old => refineWalks P n old)

theorem conditional (x : P.X 0) (n) {q} (hq : q ∈ fromEdge P x n) :
    0 ≤ q.1 ∧ connects P n (P.src 0 x) q.2 (P.dst 0 x) := by
  induction n with
  | zero =>
    change q ∈ [(1,[x])] at hq
    rw [List.mem_singleton] at hq
    subst q
    exact ⟨zero_le_one,rfl,rfl⟩
  | succ n ih =>
    change q ∈ refineWalks P n (fromEdge P x n) at hq
    obtain ⟨s,hs,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hs,hc⟩ := ih hs
    obtain ⟨hn,hc,_⟩ := step P n hc hp
    exact ⟨mul_nonneg hs hn,hc⟩

theorem avg_from (x : P.X 0) (n : ℕ) (f : List (P.X (n+1)) → ℝ) :
    avg (fromEdge P x (n+1)) f = avg (fromEdge P x n) (fun xs => avg (expand P n xs) f) := by
  change avg (refineWalks P n _) f = _
  rw [refineWalks,avg_bind]
  simp only [avg_scale,id_eq]
  rfl

theorem unit_from (x : P.X 0) (n : ℕ) : avg (fromEdge P x n) (fun _ => 1) = 1 := by
  induction n with
  | zero => change avg [(1,[x])] _ = 1; simp [avg]
  | succ n ih => rw [avg_from]; simp only [unit_expand,ih]

theorem mixture (w : P.Mass) (h : P.Good w 0) (n) (f : List (P.X n) → ℝ) :
    avg (law P w n) f = ∑ x, w 0 x * avg (fromEdge P x n) f := by
  induction n with
  | zero =>
    rw [avg_root P w h]
    refine sum_congr rfl fun x _ => ?_
    change _ = _ * avg [(1,[x])] f
    simp [avg]
  | succ n ih =>
    rw [avg_refine,ih]
    simp only [avg_from]

abbrev PairLaw (A : Type) := List (ℝ × List A × List A)

def prod (m : ℝ) (α β : Dist A) : PairLaw A :=
  α.flatMap fun p => β.map fun q => (m*p.1*q.1,p.2,q.2)

def test (μ : PairLaw A) (f : List A → List A → ℝ) :=
  (μ.map fun q => q.1 * f q.2.1 q.2.2).sum

theorem test_prod (m : ℝ) (α β : Dist A) (f : List A → List A → ℝ) :
    test (prod m α β) f = m * avg α (fun xs => avg β (f xs)) := by
  induction α with
  | nil => simp [test,prod,avg]
  | cons p α ih =>
    change test (((β.map fun q => (m*p.1*q.1,p.2,q.2))) ++ prod m α β) f = _
    have add (l r : PairLaw A) : test (l ++ r) f = test l f + test r f := by simp [test]
    rw [add,ih]
    simp only [test,avg,List.map_map,Function.comp_def,List.map_cons,List.sum_cons,mul_add,mul_assoc]
    rw [List.sum_map_mul_left β (fun q => p.1 * (q.1 * f p.2 q.2)) m,
        List.sum_map_mul_left β (fun q => q.1 * f p.2 q.2) p.1]

def couple [Fintype I] (m : I → ℝ) (α β : I → Dist A) : PairLaw A :=
  univ.toList.flatMap fun i => prod (m i) (α i) (β i)

theorem test_couple [Fintype I] (m : I → ℝ) (α β : I → Dist A)
    (f : List A → List A → ℝ) :
    test (couple m α β) f = ∑ i, m i * avg (α i) (fun xs => avg (β i) (f xs)) := by
  have aux (l : List I) : test (l.flatMap fun i => prod (m i) (α i) (β i)) f =
      (l.map fun i => m i * avg (α i) (fun xs => avg (β i) (f xs))).sum := by
    induction l with
    | nil => simp [test]
    | cons i l ih =>
      have add (l r : PairLaw A) : test (l ++ r) f = test l f + test r f := by simp [test]
      rw [List.flatMap_cons,add,test_prod,ih,List.map_cons,List.sum_cons]
  rw [couple,aux,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem unit_const (μ : Dist A) (hu : avg μ (fun _ => 1) = 1) (c : ℝ) :
    avg μ (fun _ => c) = c := by
  simp only [avg,mul_one] at hu ⊢
  rw [List.sum_map_mul_right μ Prod.fst c,hu,one_mul]

theorem glue_weight {m : ℝ} (hm : 0 < m) (q t : ℝ) :
    m*q*t = (m*q)*(m*t)/m := by field_simp

end CFMPA.Quant.Physical.Law
