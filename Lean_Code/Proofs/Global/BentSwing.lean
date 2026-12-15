import Lean_Code.Proofs.Global.BentBound
/-! R2 §4. Uniformly bounded homotopy from arbitrary marked edge arcs
to their common perpendicular. The bound is independent of the window. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.Marking Set Filter Topology CFMPA.Sharp
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

def posPair (u v : V4) (x : H) :=
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 < r+s ∧ x.val = r • u + s • v

theorem pair_foot (hn : WallNormals n) (q : Tile n) {i j : Idx} (ne : i ≠ j) :
    posPair (n (q.label i)) (n (q.label j)) (foot hn q ne) := by
  let a := Realization.edge q.A i j
  have ha : 1 < a := edge_gt_one _ ne
  have hs : 0 < (√(a^2-1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
  refine ⟨_,_,mul_nonneg hs.le (show 0 ≤ a by linarith), hs.le,by nlinarith,?_⟩
  rw [foot_formula,smul_add,smul_smul]

theorem posPair.swap {u v : V4} {x : H} (h : posPair u v x) : posPair v u x := by
  obtain ⟨r,s,hr,hs,h,e⟩ := h
  exact ⟨s,r,hs,hr,by linarith,e.trans (add_comm _ _)⟩

theorem posPair.arc {u v : V4} {x y : H} (hx : posPair u v x) (hy : posPair u v y)
    (t : I) : posPair u v (arc t x y) := by
  obtain ⟨r,s,hr,hs,h,e⟩ := hx
  obtain ⟨a,b,ha,hb,h',e'⟩ := hy
  let l := (√(-lorentz (CFMPA.Descent.Marking.chord t x y) (CFMPA.Descent.Marking.chord t x y)))⁻¹
  have hl : 0 < l := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (chord_norm t x y)))
  have ht := t.property.1
  have ht' := sub_nonneg.mpr t.property.2
  refine ⟨l*((1-t.val)*r + t.val*a),l*((1-t.val)*s + t.val*b),by positivity,by positivity,?_,?_⟩
  · rw [← mul_add]; apply mul_pos hl
    rcases ht.eq_or_lt with he|he
    · simpa [← he] using h
    nlinarith only [mul_nonneg ht' h.le,mul_pos he h']
  change l • CFMPA.Descent.Marking.chord t x y = _
  rw [CFMPA.Descent.Marking.chord,e,e']
  simp only [smul_add,smul_smul,add_smul,mul_add]
  abel

theorem swing (p : Poles n a b) (g : Tiled t a b) {D : Set J}
    {β B : ℝ} (hb : 1 < β) (gap : ∀ j i k, i ≠ k → β ≤ Realization.edge (t j).A i k)
    {e : I → H} (he : p.Bent t D B c d e) :
    ∃ U : I × I → H, Continuous U ∧ (∀ i, U i ∈ wallRegion p.vec) ∧
      (∀ s, U (s,0) ∈ plane (p.vec c)) ∧ (∀ s, U (s,1) ∈ plane (p.vec d)) ∧
      (∀ s, U (1,s) = e s) ∧ (∀ s, posPair (p.vec c) (p.vec d) (U (0,s))) ∧
      (∀ i, U i ∈ tube (p.outer t g.hn D) (width β B)) := by
  obtain ⟨j,hj,i,k,ne,rfl,rfl⟩ := he.edge
  let q := p.aligned_tile (t j)
  let hn := p.aligned_hn g.hn
  let u := foot hn q ne
  let v := foot hn q ne.symm
  have hu : u ∈ wallRegion p.vec := q.mem hn _
  have hv : v ∈ wallRegion p.vec := q.mem hn _
  let E (s : I) := arc s u v
  have hE (s : I) : E s ∈ wallRegion p.vec := (wallArc s ⟨u,hu⟩ ⟨v,hv⟩).property
  have hc : Continuous E := (continuous_wallArc (n := p.vec) (x := fun _ => ⟨u,hu⟩)
    (y := fun _ => ⟨v,hv⟩) (continuous_id' (X := I)) continuous_const continuous_const).subtype_val
  let U (s : I × I) := arc s.1 (E s.2) (e s.2)
  refine ⟨U,?_,fun s => (wallArc s.1 ⟨E s.2,hE _⟩ ⟨e s.2,he.chamber _⟩).property,?_,?_,?_,?_,?_⟩
  · exact (continuous_wallArc (n := p.vec) (x := fun s : I × I => ⟨E s.2,hE _⟩)
      (y := fun s => ⟨e s.2,he.chamber _⟩) continuous_fst
      ((hc.comp continuous_snd).subtype_mk _) ((he.cont.comp continuous_snd).subtype_mk _)).subtype_val
  · intro s
    simp only [U,E,arc_zero]
    exact arc_plane s (nearest_foot hn q ne).1.1 he.left
  · intro s
    simp only [U,E,arc_one]
    exact arc_plane s (nearest_foot hn q ne).1.2.1 he.right
  · exact fun s => arc_one _ _
  · intro s
    simp only [U,arc_zero]
    exact (pair_foot hn q ne).arc (pair_foot hn q ne.symm).swap s
  intro s
  have h := foot_bound hn q ne hb (gap j i k ne) he.left he.right
    (he.diam s.2 0) (he.diam s.2 1) (he.diam 0 1)
  refine ⟨u,⟨j,hj,_,rfl⟩,arc_bound s.1 (arc_bound s.2 ?_ h.2) h.1⟩
  rw [u.property.1,neg_neg]
  exact (product_one _ _).trans h.2
end CFMPA.Quant.Axis.Poles
