import Lean_Code.Proofs.Descent.Plane

/-! Edges and exceptional one-dimensional slices of a face. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

variable (A : Realization.Gram)

theorem adj_ne {w v : Wall} (h : adjacent w v) : w ≠ v := by
  rintro rfl
  cases w <;> simp [adjacent] at h

theorem on_side_cut (k l : Idx) (ne : k ≠ l) (u : Wall)
    (hu : u ≠ .inl k) (hv : u ≠ .inr l) :
    ∃ p, level (normal A (.inl k)) p = 0 ∧ level (normal A (.inr l)) p = 0 ∧
      level (normal A u) p ≠ 0 := by
  have third : ∀ i j : Idx, ∃ t : Idx, i ≠ t ∧ j ≠ t := by decide
  obtain ⟨j,hj,hk⟩ := third l k
  rcases u with m|m
  · have hm : m ≠ k := fun e => hu (congrArg Sum.inl e)
    obtain ⟨a,ha,ka,h⟩ : ∃ a : Idx, l ≠ a ∧ k ≠ a ∧ (m = l ∨ m = a) := by
      by_cases h : m = l
      · exact ⟨j,hj,hk,.inl h⟩
      exact ⟨m,Ne.symm h,hm.symm,.inr rfl⟩
    obtain ⟨b,e⟩ := corner_mem A ha
    obtain ⟨p,hp⟩ := point_onto b.total
    refine ⟨p,by simp [hp,corner,scale,ray,ne,ka],by rw [level_cut,hp,e],?_⟩
    have hc : 0 < edge A l a := lt_trans zero_lt_one (edge_gt_one A ha)
    rcases h with rfl|rfl <;> simp only [level_side,hp,neg_ne_zero,corner,scale,ray] <;>
      split_ifs <;> positivity
  · have hm : m ≠ l := fun e => hv (congrArg Sum.inr e)
    obtain ⟨b,e⟩ := corner_mem A hj
    obtain ⟨p,hp⟩ := point_onto b.total
    exact ⟨p,by simp [hp,corner,scale,ray,ne,hk],by rw [level_cut,hp,e],
      by rw [level_cut,hp]; exact disjoint_cuts b hm.symm e⟩

theorem on_two {w v u : Wall} (h : adjacent w v) (hu : u ≠ w) (hv : u ≠ v) :
    ∃ p, level (normal A w) p = 0 ∧ level (normal A v) p = 0 ∧ level (normal A u) p ≠ 0 := by
  rcases w with k|k <;> rcases v with l|l
  · rcases u with m|m
    · have h1 : k ≠ m := fun e => hu (congrArg Sum.inl e.symm)
      have h2 : l ≠ m := fun e => hv (congrArg Sum.inl e.symm)
      obtain ⟨p,hp⟩ := point_onto (x := Pi.single m 1) (by simp)
      exact ⟨p,by simp [hp,h1],by simp [hp,h2],by simp [hp]⟩
    · have third : ∀ i j : Idx, ∃ t : Idx, i ≠ t ∧ j ≠ t := by decide
      obtain ⟨j,h1,h2⟩ := third k l
      obtain ⟨p,hp⟩ := point_onto (x := Pi.single j 1) (by simp)
      refine ⟨p,by simp [hp,h1],by simp [hp,h2],?_⟩
      simp [hp,row,Pi.single_apply]
      by_cases e : m = j
      · simp [e,A.diag]
      linarith [A.off m j e]
  · exact on_side_cut A k l h u hu hv
  · obtain ⟨p,hp,hq,hr⟩ := on_side_cut A l k (Ne.symm h) u hv hu
    exact ⟨p,hq,hp,hr⟩
  · exact False.elim h

theorem edge_affine (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2) (c x y z : ℝ) :
    edgeGraph b i d k (c * (x-y) + z) =
      c • (edgeGraph b i d k x - edgeGraph b i d k y) + edgeGraph b i d k z := by
  ext j
  refine k.succAboveCases ?_ (fun t => ?_) j
  · simp only [edgeGraph,edgeHeight,axis_k,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,div_eq_mul_inv]
    ring
  · simp only [edgeGraph,axis_other,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]

def triple (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2) (e : Vec) : AffineSubspace ℝ ℝ where
  carrier := {r | planeLevel b i e (edgeGraph b i d k r) = 0}
  smul_vsub_vadd_mem c x y z hx hy hz := by
    change level e (graph b i (edgeGraph b i d k (c * (x-y) + z))) = 0
    simp only [Set.mem_setOf,planeLevel] at hx hy hz
    rw [edge_affine,graph_affine,level_affine,hx,hy,hz]
    ring

def EdgeUnique (w : Wall) (i : Fin 3) (k : Fin 2) (r : ℝ) : Prop :=
  ∀ v u : Wall, adjacent w v → u ≠ w → u ≠ v → planeGrad (normal A w) i (normal A v) k ≠ 0 →
    planeLevel (normal A w) i (normal A u)
      (edgeGraph (normal A w) i (normal A v) k r) ≠ 0

theorem unique_edge (w : Wall) (i : Fin 3) (hi : grad (normal A w) i ≠ 0) (k : Fin 2) :
    ∀ᵐ r : ℝ, EdgeUnique A w i k r := by
  apply eventually_all.mpr
  intro v
  apply eventually_all.mpr
  intro u
  by_cases h : adjacent w v ∧ u ≠ w ∧ u ≠ v ∧ planeGrad (normal A w) i (normal A v) k ≠ 0
  · have hne : triple (normal A w) i (normal A v) k (normal A u) ≠ ⊤ := by
      intro he
      obtain ⟨p,hp,hq,hr⟩ := on_two A h.1 h.2.1 h.2.2.1
      let y := drop i p
      have hy : graph (normal A w) i y = p := graph_drop hi hp
      have hz : planeLevel (normal A w) i (normal A v) y = 0 := by rw [planeLevel,hy,hq]
      have ht : y (k.succAbove 0) ∈ triple (normal A w) i (normal A v) k (normal A u) := by
        rw [he]; trivial
      change level (normal A u) (graph (normal A w) i
        (edgeGraph (normal A w) i (normal A v) k (y (k.succAbove 0)))) = 0 at ht
      rw [edge_recover h.2.2.2 hz,hy] at ht
      exact hr ht
    have ae : ∀ᵐ r : ℝ, r ∉ triple (normal A w) i (normal A v) k (normal A u) :=
      ae_iff.mpr (by simpa using Measure.addHaar_affineSubspace MeasureTheory.volume _ hne)
    exact ae.mono fun _ hy _ _ _ _ => hy
  exact Eventually.of_forall fun _ h1 h2 h3 h4 => (h ⟨h1,h2,h3,h4⟩).elim

theorem adjacent_of_hit {w v : Wall} {p : Param} (hp : p ∈ region A) (hn : w ≠ v)
    (hw : level (normal A w) p = 0) (hv : level (normal A v) p = 0) :
    adjacent w v := by
  rcases w with j|j <;> rcases v with l|l <;> simp only [adjacent,level_side,level_cut,
    neg_eq_zero] at *
  · exact fun h => hn (congrArg Sum.inl h)
  · rintro rfl
    have H := hp.strictRow j
    linarith
  · rintro rfl
    have H := hp.strictRow j
    linarith
  · exact disjoint_cuts hp (fun h => hn (congrArg Sum.inr h)) hw hv

theorem active_neighbor {w v : Wall} {i : Fin 3} (hi : grad (normal A w) i ≠ 0) {k : Fin 2}
    (h : planeGrad (normal A w) i (normal A v) k ≠ 0) {r : ℝ}
    (hr : edgeGraph (normal A w) i (normal A v) k r ∈ face A (normal A w) i) :
    adjacent w v := by
  refine adjacent_of_hit A hr ?_ (level_graph hi _) (edge_zero h _)
  rintro rfl
  exact h (by rw [planeGrad,div_self hi,one_mul,sub_self])

end CFMPA.Density.Flux
