import Lean_Code.Foundations.Winding.Cochain
import Lean_Code.Foundations.Annulus.Disk

/-! R1 §4. From bounds at a *single* contact to the estimates for
all paths. A repeated vertex costs as many widths as its multiplicity.
No estimate on the total variation of a principal endpoint angle is assumed. -/
namespace CFMP7.Annulus
open Real Ball Finset
open Winding (away)
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {f : Split V}

private def keep (f : Split V) (q : V → ℝ) (x : V) := if x ∈ old f then q x else 0

private theorem seed_kept {s l : List V} (h : Refines D v f s l) (q : V → ℝ) :
    (l.map (keep f q)).sum = (s.map (keep f q)).sum := by
  induction h with
  | refl => rfl
  | step _ _ _ _ ho ih =>
    rw [← ih]
    simp [keep, ho]

private theorem split_sum (q : V → ℝ) (l : List V)
    (h : ∀ i ∈ l, i ∉ old f → i ∈ inserted f) :
    (l.map q).sum = (l.map (keep f q)).sum + ∑ i ∈ inserted f, (l.count i : ℝ) * q i := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp only [List.count_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, beq_iff_eq,
      Finset.sum_ite_eq]
    by_cases hx : x ∈ old f
    · have hnx : x ∉ inserted f := fun hi => (Finset.mem_sdiff.mp hi).2 hx
      simp [keep,hx,hnx]
      ring
    · have hix := h x List.mem_cons_self hx
      simp [keep,hx,hix]
      ring

theorem cost_split (hv : Valid D v f) (k : Fin f.n) (q : V → ℝ) :
    ((f.mid k).map q).sum = ((seed f (f.tag k)).map q).sum +
      ∑ i ∈ inserted f, ((f.mid k).count i : ℝ) * q i := by
  have h : ∀ i ∈ f.mid k, i ∉ old f → i ∈ inserted f := by
    intro i hi hio
    refine Finset.mem_sdiff.mpr ⟨?_, hio⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨mem_univ _,hv.pos k⟩,
      List.mem_toFinset.mpr hi⟩
  have he := seed_kept (hv.built k) q
  simp only [route, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
    add_right_inj, add_left_inj] at he
  rw [split_sum q _ h, he]
  suffices (seed f (f.tag k)).map (keep f q) = (seed f (f.tag k)).map q by rw [this]
  rcases f.tag k with j | (j | j)
  · have hx : f.x j ∈ old f :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    simp [seed, keep, hx]
  · have hy : f.y j ∈ old f :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ j))
    simp [seed, keep, hy]
  · rfl

private theorem cost_split_le (hv : Valid D v f) (k : Fin f.n) (q d : V → ℝ)
    (hd : ∀ i ∈ inserted f, q i ≤ d i) :
    ((f.mid k).map q).sum ≤ ((seed f (f.tag k)).map q).sum +
      ∑ i ∈ inserted f, ((f.mid k).count i : ℝ) * d i := by
  rw [cost_split hv k q]
  exact add_le_add_right (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hd i hi) (Nat.cast_nonneg _)) _


private theorem away_refine {s l : List V} (h : Refines D v f s l)
    (hs : ∀ i ∈ s, away v i) : ∀ i ∈ l, away v i := by
  induction h with
  | refl => exact hs
  | @step l r u w z _ _ _ fresh _ ih =>
    intro i hi
    by_cases hz : i = z
    · subst i
      exact ⟨fun h => fresh ⟨0,h.symm⟩, fun h => fresh ⟨1,h.symm⟩⟩
    apply ih
    simpa [hz] using hi

omit [DecidableEq V] in
theorem radial_chain {x y : V} {l : List V} (d m : V → ℝ)
    (hc : ∀ u w, rim D u w → |m u - m w| ≤ d u/2 + d w/2)
    (hl : (x :: (l ++ [y])).IsChain (rim D)) :
    |m x - m y| ≤ d x/2 + d y/2 + (l.map d).sum := by
  induction l generalizing x with
  | nil => simpa using hc x y (List.isChain_cons_cons.mp hl).1
  | cons z zs ih =>
    have hh := List.isChain_cons_cons.mp hl
    simp only [List.map_cons, List.sum_cons]
    linarith only [abs_sub_le (m x) (m z) (m y), hc x z hh.1, ih hh.2]

omit [DecidableEq V] in
theorem angular_chain {x y : V} {l : List V} (n : V → Spec.V4) (q : V → ℝ)
    (hc : ∀ u w, rim D u w → away v u → away v w → |turn (n u) (n w)| ≤ q u + q w)
    (hl : (x :: (l ++ [y])).IsChain (rim D))
    (ha : ∀ i ∈ x :: (l ++ [y]), away v i) :
    |traceAngle n (x :: (l ++ [y]))| ≤ q x + q y + (l.map (fun i => 2*q i)).sum := by
  induction l generalizing x with
  | nil =>
    simpa [traceAngle] using hc x y (List.isChain_cons_cons.mp hl).1
      (ha x (by simp)) (ha y (by simp))
  | cons z zs ih =>
    have hh := List.isChain_cons_cons.mp hl
    have hc' := hc x z hh.1 (ha x (by simp)) (ha z (by simp))
    have ih' := ih hh.2 (fun i hi => ha i (List.mem_cons_of_mem _ hi))
    have he : traceAngle n (x :: ((z :: zs) ++ [y])) =
        turn (n x) (n z) + traceAngle n (z :: (zs ++ [y])) := by simp [traceAngle]
    rw [he, List.map_cons, List.sum_cons]
    linarith only [abs_add_le (turn (n x) (n z)) (traceAngle n (z :: (zs ++ [y]))), hc', ih']

/-- Contact data needed in one concentric chart. m is the midpoint
of a disk's log-radial interval, with the walls assigned 0 and H. -/
structure Contacts (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4)
    (d m : V → ℝ) (H : ℝ) (gap : Fin 4 → ℝ) : Prop where
  lower : m (v 0) = 0
  upper : m (v 1) = H
  leftWidth : d (v 0) = 0
  rightWidth : d (v 1) = 0
  nonneg : ∀ i, 0 ≤ d i
  waistGap : ∀ i, gap i = |m (waist v i).1 - m (waist v i).2| -
    d (waist v i).1 / 2 - d (waist v i).2 / 2
  radial : ∀ u w, rim D u w → |m u - m w| ≤ d u/2 + d w/2
  angular : ∀ u w, rim D u w → away v u → away v w →
    |turn (n u) (n w)| ≤ alpha (d u) + alpha (d w)

theorem per_branch {n : V → Spec.V4} {d m : V → ℝ} {H : ℝ} {gap : Fin 4 → ℝ}
    (hv : Valid D v f) (hi : Function.Injective v) (hc : Contacts D v n d m H gap)
    (k : Fin f.n) :
    required H (d (v 2)) (d (v 3)) gap |traceAngle n (route v (f.tag k) (f.mid k))| (f.tag k) ≤
      initial (d ∘ f.x) (d ∘ f.y) (f.tag k) +
        ∑ i ∈ inserted f, ((f.mid k).count i : ℝ) * d i := by
  have hr := radial_chain d m hc.radial (hv.frozen k)
  have he := cost_split hv k d
  rcases ht : f.tag k with j | (j | j)
  · rw [ht] at hr he
    simp only [ends, seed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hc.lower, hc.upper, hc.leftWidth, hc.rightWidth] at hr he
    simp only [required, initial, Function.comp_apply]
    rw [zero_sub, abs_neg] at hr
    linarith [le_abs_self H]
  · have haway : ∀ i ∈ route v (f.tag k) (seed f (f.tag k)), away v i := by
      rw [ht]
      intro i hmem
      simp only [route, ends, seed, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl|rfl|rfl
      · exact ⟨hi.ne (by decide), hi.ne (by decide)⟩
      · have hy : f.y j ∉ Set.range v := hv.free _ (mem_union_right _
          (mem_image_of_mem _ (mem_univ j)))
        exact ⟨fun h => hy ⟨0,h.symm⟩, fun h => hy ⟨1,h.symm⟩⟩
      · exact ⟨hi.ne (by decide), hi.ne (by decide)⟩
    have ha := angular_chain n (fun i => alpha (d i)) hc.angular (hv.frozen k)
      (away_refine (hv.built k) haway)
    have hl := cost_split_le hv k (fun i => 2*alpha (d i)) d (fun i _ => alpha_le_half (hc.nonneg i))
    rw [ht] at ha hl
    simp only [ends, seed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ha hl
    simp only [required, initial, route, ends, Function.comp_apply]
    linarith only [ha, hl]
  · rw [ht] at hr he
    simp only [seed, List.map_nil, List.sum_nil, zero_add, ends] at hr he
    simp only [required, initial, hc.waistGap]
    linarith only [hr, he]

end
end CFMP7.Annulus
