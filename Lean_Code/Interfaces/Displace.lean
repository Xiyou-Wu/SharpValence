import Lean_Code.Interfaces.DiskFlow

/-! R2 Lemma displace. Quantification over every actual chamber and
every ordering of its labels, and over independent square-summable
flows on the edges of the development. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Assembly
open CFMPA.Descent CFMPA.Descent.Actual CFMPA.Cover
open scoped unitInterval Classical
attribute [local instance] Flow.finite
variable {W J T : Type} {n : W → V4} {t : J → Tile n} {a b : W}

def OnEdge (t : J → Tile n) (i j : W) :=
  ∃ u v w, (t u).label v = i ∧ (t u).label w = j

structure OnLift (t : J → Tile n) (a b : W) (F : Flow W) : Prop where
  layers : ∀ m z, z ∈ F.G m → Off a b z
  links : ∀ m x, OnEdge t (F.src m x) (F.dst m x)

theorem read_pair (A : Realization.Gram) (i j : Idx) (ne : i ≠ j) :
    edge A i j = Frame.slots A (Glue.index i j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact edge_swap _ _ _ | exact (ne rfl).elim

theorem finite_lengths [Fintype T] [Nonempty T] (P : Pairing T)
    {L : Spec.Edge P → ℝ} (f : J → T)
    (reads : ∀ j i, Frame.slots (t j).A i = cosh (L (read P (f j,i)))) :
    ∃ B, 1 ≤ B ∧ ∀ i j, OnEdge t i j → -lorentz (n i) (n j) ≤ B := by
  let g (s : T × Fin 6) := cosh (L (read P s))
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have one : 1 ≤ g s := Real.one_le_cosh _
  refine ⟨g s,one,?_⟩
  rintro i j ⟨u,v,w,rfl,rfl⟩
  rw [Tile.product]
  by_cases ne : v = w
  · rw [ne,(t u).A.diag]
    linarith
  change edge (t u).A v w ≤ _
  rw [read_pair _ _ _ ne,reads]
  exact hs _ (Finset.mem_univ _)

theorem flow_energy {F : Flow W} {w : F.Mass}
    (hs : Summable (fun m => ∑ v ∈ F.G m, (F.b w v)^2)) :
    ∃ S, ∀ s : Finset W, ∑ v ∈ s, (F.b w v)^2 ≤ S := by
  classical
  let layer (v : W) := if h : ∃ m, v ∈ F.G m then h.choose else 0
  refine ⟨_,fun s => le_trans ?_ (hs.sum_le_tsum (s.image layer)
    (fun m _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  rw [← Finset.sum_biUnion (show (↑(s.image layer) : Set ℕ).PairwiseDisjoint F.G
    from fun m _ l _ => F.apart m l)]
  let s' := s.filter (fun v => ∃ m, v ∈ F.G m)
  have he : ∑ v ∈ s', (F.b w v)^2 = ∑ v ∈ s, (F.b w v)^2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro v hv hv'
    have hh : ¬∃ m, v ∈ F.G m := fun e => hv' (Finset.mem_filter.mpr ⟨hv,e⟩)
    simp [Flow.b,hh]
  rw [← he]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv'
    obtain ⟨hv,h0⟩ := Finset.mem_filter.mp hv' 
    by_cases h : ∃ m, v ∈ F.G m
    · exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem layer hv,by
        rw [show layer v = h.choose from dif_pos h]; exact h.choose_spec⟩
    exact False.elim (h h0)
  exact fun _ _ _ => sq_nonneg _

structure Displacement (t : J → Tile n) (a b c d : W) (p : Poles n a b) : Prop where
  angular : ∀ {F : Flow W} {w : F.Mass}, OnLift t a b F → F.Good w 0 →
    Summable (fun m => ∑ v ∈ F.G m, (F.b w v)^2) →
    (∀ x, 0 < w 0 x → F.src 0 x = c ∧ F.dst 0 x = d) → (∑ x, w 0 x = 1) →
    ∀ γ : Path (p.z c) (p.z d), p.Walk t c d γ →
      |variation γ| ≤ p.ψ c + p.ψ d + 2 * ∑' v, F.b w v * p.ψ v
  radial : ∀ {F : Flow W} {w : F.Mass}, OnLift t a b F → F.Good w 0 →
    Summable (fun m => ∑ v ∈ F.G m, (F.b w v)^2) →
    ∀ (l : ℕ) (i j : W) (s : Finset (F.X l)), 0 < (∑ x ∈ s, w l x) →
    (∀ x ∈ s, F.src l x = i ∧ F.dst l x = j) →
    ∃ u : F.Mass, F.Good u l ∧ (∑ x, u l x = 1) ∧
      (∀ x, u l x = if x ∈ s then w l x / (∑ y ∈ s, w l y) else 0) ∧
      (∀ v, (∑ x ∈ s, w l x) * F.after l u v ≤ F.b w v) ∧
      p.radial i j ≤ p.h i + p.h j + 2 * ∑' v, F.after l u v * p.h v

theorem displace {c d : W} (p : Poles n a b) (g : Tiled t a b) (f : FaceAt t a b c d d)
    {B : ℝ} (hb : 1 ≤ B) (h : ∀ i j, OnEdge t i j → -lorentz (n i) (n j) ≤ B) :
    Displacement t a b c d p := by
  constructor
  · intro F w L hw hs hi one γ hγ
    obtain ⟨S,hS⟩ := flow_energy (F := F) (w := w) hs
    rw [(p.complete g f hγ).2.1]
    exact p.angular g.hn g.hab hb L.layers (fun _ _ => h _ _ (L.links _ _)) hw hS hi one
  intro F w L hw hs l i j s q ends
  obtain ⟨S,hS⟩ := flow_energy (F := F) (w := w) hs
  exact p.radial_edge g.hn g.hab hb L.layers (fun _ _ => h _ _ (L.links _ _)) hw hS
    (Nat.zero_le _) s q ends

theorem actual_displace [Fintype T] [Nonempty T] (P : Pairing T) (h : Review.NoReturn P)
    (seven : Seven P) {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    ∃ (Q : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    ∀ b, Nonempty (Members Q b) →
      ∃ (n : ↥(Labels r b) → V4) (t : Members Q b → Tile n),
        (∀ cell, (t cell).label = label r cell) ∧
        (∀ cell i, Frame.slots (t cell).A i = cosh (L (read P ((base cell).1,i)))) ∧
        ∀ j perm, ProjectedTurn t j perm
          (dihedral P (cosh ∘ L) ((base j).1,Glue.index (perm 0) (perm 1))) ∧
          ∀ p : Poles n ((t j).label (perm 0)) ((t j).label (perm 1)),
            Displacement t _ _ ((t j).label (perm 2)) ((t j).label (perm 3)) p := by
  obtain ⟨Q,r,dev⟩ := actual_omega P h seven g
  refine ⟨Q,r,fun b hb => ?_⟩
  obtain ⟨n,t,labels,reads,all⟩ := dev b hb
  obtain ⟨B,hB,H⟩ := finite_lengths (t := t) P (fun j => (base j).1) reads
  exact ⟨n,t,labels,reads,fun j perm => ⟨(all j perm).projected_turn,fun p =>
    displace p (all j perm).1 (initial_face _ _ _) hB H⟩⟩
end CFMPA.Quant.Axis
#print axioms CFMPA.Quant.Axis.actual_displace
