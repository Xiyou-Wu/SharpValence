import Lean_Code.Foundations.Assembly.Sources
import Lean_Code.Foundations.Annulus.Chart

/-! R1 §5. Single-axis routes need only the actual paths and ledger.
    Chart geometry supplies all cost and area inequalities independently. -/
namespace CFMP7.Flow
open Ball Annulus Real Finset
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {x y : V}
  {v : Tet V} {n : V → Spec.V4} {p : V → V3}

def SingleFrozen (D : Ball.Complex V) (x y : V) (B : Batch V) : Prop :=
  ∀ k, 0 < B.w k → (x :: (B.mid k ++ [y])).IsChain (rim D)

def SingleRoutes (D : Ball.Complex V) (x y : V) : Prop :=
  ∃ (B : Batch V) (start : Finset V) (vs : List V),
    (∀ k, 0 ≤ B.w k) ∧ (∑ k, B.w k) = 1 ∧
    start.card = 7 ∧ (∀ i ∈ start, through B.mid B.w i = 1/7) ∧
    Trace (through B.mid B.w) singleSeed vs ∧
    vs.Nodup ∧ Disjoint start vs.toFinset ∧
    start ∪ vs.toFinset = support B.mid B.w ∧ SingleFrozen D x y B

theorem cost_on_support (d : V → ℝ) (l : List V) (S : Finset V) (h : ∀ i ∈ l, i ∈ S) :
    (l.map d).sum = ∑ i ∈ S, (l.count i : ℝ) * d i := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp only [List.count_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, beq_iff_eq,
      Finset.sum_ite_eq, if_pos (h x List.mem_cons_self)]
    ring

/-- Charging on an arbitrary subset also works with repeated visits to
    axial vertices, since each axial width vanishes. -/
theorem chart_charge (C : Chart D v n) (S : Finset V) :
    ∑ i ∈ S, Annulus.B (rayWidth n i) ≤ C.H := by
  have ht := total_of_disk_integrals (fun i h => ⟨(C.radius i h).le,C.small h⟩)
    (fun _ => C.width_eq_disk) C.area
  have he : ∑ i ∈ S ∩ C.outer, Annulus.B (rayWidth n i) =
      ∑ i ∈ S, Annulus.B (rayWidth n i) := by
    refine sum_subset inter_subset_left ?_
    intro i hi ho
    by_cases h : i = v 0
    · simp [h,C.left_width,Annulus.B]
    by_cases h' : i = v 1
    · simp [h',C.right_width,Annulus.B]
    exact (ho (mem_inter.mpr ⟨hi,(C.members i).mpr ⟨h,h'⟩⟩)).elim
  rw [← he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right ?_) ht
  intro i _ _
  apply log_nonneg
  generalize rayWidth n i / 2 = u
  nlinarith [cosh_pos u,cosh_sq u,sq_nonneg (sinh u)]

theorem SingleRoutes.project (h : SingleRoutes D (v 0) (v 1))
    (hne : v 0 ≠ v 1) (C : Chart D v n)
    (hx : cosh C.H = X p (v 0) (v 1)) : Ball.Single D p (v 0) (v 1) := by
  obtain ⟨F,start,vs,hw,hm,hs,hi,tr,hn,hd,he,hf⟩ := h
  let e := (Fintype.equivFin F.Path).symm
  have hμ : through (F.mid ∘ e) (F.w ∘ e) = through F.mid F.w := by
    funext i
    exact Equiv.sum_comp e (fun k => F.w k * ((F.mid k).count i : ℝ))
  have hsupp : start ∪ vs.toFinset = support (F.mid ∘ e) (F.w ∘ e) := by
    rw [he]
    ext i
    rw [← through_pos _ _ hw, ← through_pos (F.mid ∘ e) (F.w ∘ e) (fun k => hw (e k)), hμ]
  refine ⟨C.H,_,F.w ∘ e,F.mid ∘ e,start,vs,rayWidth n,C.pos.le,hx,fun k => hw (e k),
    (Equiv.sum_comp e F.w).trans hm,hs,by rw [hμ]; exact hi,by rw [hμ]; exact tr,
    hn,hd,hsupp,fun k => hf (e k),?_,chart_charge C _⟩
  intro k hk
  have hr := radial_chain _ _ C.radial (hf (e k) hk)
  rw [C.left_width,C.right_width] at hr
  have h0 : C.middle (v 0) = 0 := by simp [Chart.middle]
  have h1 : C.middle (v 1) = C.H := by simp [Chart.middle,hne.symm]
  rw [h0,h1,zero_sub,abs_neg,abs_of_pos C.pos, cost_on_support _ _ (start ∪ vs.toFinset)
    (fun i hi => by rw [he]; exact (mem_support _ _ _).mpr ⟨e k,hk,hi⟩)] at hr
  simpa using hr

def sevenBatch (a : Fin 7 → V) : Batch V :=
  ⟨Fin 7,inferInstance,fun _ => .inl 0,fun j => [a j],fun _ => 1/7⟩

theorem seven_load {a : Fin 7 → V} (ha : Function.Injective a) (j : Fin 7) :
    through (sevenBatch a).mid (sevenBatch a).w (a j) = 1/7 := by
  simp [through,sevenBatch,List.count_cons,ha.eq_iff,mul_ite]

theorem seven_support (a : Fin 7 → V) :
    support (sevenBatch a).mid (sevenBatch a).w = univ.image a := by
  ext i
  rw [mem_support]
  simp [sevenBatch,eq_comm]

omit [DecidableEq V] in
theorem seven_mass (a : Fin 7 → V) : ∑ k, (sevenBatch a).w k = 1 := by
  change (∑ _ : Fin 7, (1:ℝ)/7) = 1
  norm_num

theorem single_of_frozen {a : Fin 7 → V} (ha : Function.Injective a)
    (hz : ∀ i, rim D x (a i) ∧ rim D (a i) y) : SingleRoutes D x y := by
  refine ⟨sevenBatch a,univ.image a,[],fun _ => by change (0:ℝ) ≤ 1/7; norm_num,
    seven_mass a,by simp [card_image_of_injective _ ha],?_,.stop _,List.nodup_nil,
    by simp,by simp [seven_support],?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact seven_load ha j
  · intro k _
    change [x,a k,y].IsChain (rim D)
    simpa using hz k

end
end CFMP7.Flow
