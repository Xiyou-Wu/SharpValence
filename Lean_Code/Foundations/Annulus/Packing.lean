import Lean_Code.Foundations.Annulus.Routes
import Lean_Code.Foundations.Annulus.Area

/-! R1 revision, §§3–4. Summing areas over the entire set of nonaxial
disks implies the bound for the actual inserted vertices. The two groups
of five are counted exactly once; a disk outside the original ball is
never indexed. -/
namespace CFMP7.Annulus
open Real Ball Finset
open Winding (away)
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {f : Split V}

private theorem preserve_count {s l : List V} (h : Refines D v f s l)
    (i : V) (hi : i ∈ Set.range v) :
    l.count i = s.count i := by
  induction h with
  | refl => rfl
  | @step l r u w z _ _ _ fresh _ ih =>
    have hn : z ≠ i := fun he => fresh (he.symm ▸ hi)
    rw [← ih]
    simp [List.count_cons, hn]

theorem inserted_free (hv : Valid D v f) (i : V) (hi : i ∈ inserted f) : i ∉ Set.range v := by
  intro hr
  obtain ⟨hl,ho⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hl
  have hc := preserve_count (hv.built k) i hr
  simp only [route, List.count_cons, List.count_append, add_left_inj] at hc
  have hm := List.mem_toFinset.mp hk
  have hm' : i ∈ seed f (f.tag k) := List.count_pos_iff.mp
    (by rw [← hc]; exact List.count_pos_iff.mpr hm)
  apply ho
  generalize f.tag k = t at hm'
  rcases t with j | (j | j)
  · simp [seed] at hm'
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,hm'.symm⟩)
  · simp [seed] at hm'
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,hm'.symm⟩)
  · simp [seed] at hm'

private theorem old_sum (hv : Valid D v f) (g : V → ℝ) :
    ∑ i ∈ old f, g i = (∑ j, g (f.x j)) + ∑ j, g (f.y j) := by
  let c : Fin 5 ⊕ Fin 5 → V := Sum.elim f.x f.y
  have he : old f = Finset.univ.image c := by
    ext x
    simp [old,c, Sum.exists]
  have hi : Set.InjOn c (Finset.univ : Finset (Fin 5 ⊕ Fin 5)) := by
    rw [← Finset.card_image_iff]
    rw [← he,hv.distinct]
    simp
  rw [he,Finset.sum_image hi,Fintype.sum_sum_type]
  rfl

theorem packed_of_total {S : Finset V} (hv : Valid D v f) (hi : Function.Injective v)
    (hS : ∀ i, i ∈ S ↔ away v i)
    {d : V → ℝ} {H : ℝ} (ht : ∑ i ∈ S, B (d i) ≤ H) :
    packed (inserted f) d (d ∘ f.x) (d ∘ f.y) H (d (v 2)) (d (v 3)) := by
  let T := old f ∪ inserted f
  have hf : ∀ i ∈ T, i ∉ Set.range v := by
    intro i hi'
    rcases mem_union.mp hi' with h|h
    · exact hv.free i h
    · exact inserted_free hv i h
  have hs : insert (v 2) (insert (v 3) T) ⊆ S := by
    intro i h
    rw [hS]
    simp only [mem_insert] at h
    rcases h with rfl|rfl|hm
    · exact ⟨hi.ne (by decide),hi.ne (by decide)⟩
    · exact ⟨hi.ne (by decide),hi.ne (by decide)⟩
    · exact ⟨fun he => hf i hm ⟨0,he.symm⟩,fun he => hf i hm ⟨1,he.symm⟩⟩
  have h2 : v 2 ∉ T := fun h => hf _ h ⟨2,rfl⟩
  have h3 : v 3 ∉ T := fun h => hf _ h ⟨3,rfl⟩
  have h2' : v 2 ∉ insert (v 3) T := by simp [hi.ne (show (2:Fin 4) ≠ 3 by decide), h2]
  have hb (i : V) : 0 ≤ B (d i) := by
    unfold B
    apply log_nonneg
    nlinarith [cosh_pos (d i/2), cosh_sq (d i/2), sq_nonneg (sinh (d i/2))]
  have hl := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hb i)) ht
  have hd : Disjoint (old f) (inserted f) :=
    Finset.disjoint_left.mpr fun _ ho h => (Finset.mem_sdiff.mp h).2 ho
  rw [Finset.sum_insert h2', Finset.sum_insert h3, Finset.sum_union hd, old_sum hv] at hl
  unfold packed
  simp only [Function.comp_apply]
  linarith only [hl]

def diskIntegral (c : ℂ) (r : ℝ) : ℝ :=
  ∫ t in 0..r, t * (∫ θ in 0..2*π, (‖circleMap c t θ‖^2)⁻¹)

omit [DecidableEq V] in
theorem total_of_disk_integrals {S : Finset V} {c : V → ℂ} {r d : V → ℝ} {H : ℝ}
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i < ‖c i‖)
    (hd : ∀ i ∈ S, d i = width ‖c i‖ (r i))
    (ht : ∑ i ∈ S, diskIntegral (c i) (r i) ≤ 2*π*H) :
    ∑ i ∈ S, B (d i) ≤ H := by
  apply le_of_mul_le_mul_left _ two_pi_pos
  rw [Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun i hi => by
    rw [hd i hi]
    exact (disk_area (hr i hi).1 (hr i hi).2).symm.le) ht

end
end CFMP7.Annulus
