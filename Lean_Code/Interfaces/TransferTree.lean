import Lean_Code.Interfaces.TargetAngle

/-! Detour trees are invariant under reindexing all walls and embedding
the origin tiles into the family of lifted target blocks. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima CFMPA.Descent.Marking
variable {W U J K : Type} {n : W → V4} {m : U → V4} {t : J → Tile n} {u : K → Tile m}
    {a b c d : W}

theorem OuterTree.reindex {D : Set K} (l : W ≃ U) (v : J → K)
    (hv : ∀ i j, (u (v i)).label j = l ((t i).label j))
    (tree : OuterTree t a b (v ⁻¹' D) c d) :
    OuterTree u (l a) (l b) D (l c) (l d) := by
  have off : ∀ {i}, Off a b i → Off (l a) (l b) (l i) :=
    fun h => ⟨l.injective.ne h.1,l.injective.ne h.2⟩
  have mem : ∀ {j z}, z ∈ range (t j).label → l z ∈ range (u (v j)).label := by
    rintro j z ⟨i,rfl⟩
    exact ⟨i,hv j i⟩
  induction tree with
  | @start j i k hj ne hi hk =>
    rw [← hv,← hv]
    exact .start hj ne (by rw [hv]; exact off hi) (by rw [hv]; exact off hk)
  | split h _ _ left right =>
    obtain ⟨hc,hw,hd,j,mc,mw,md⟩ := h
    exact .split ⟨off hc,off hw,off hd,v j,mem mc,mem mw,mem md⟩ left right

theorem tree_inj (sep : SeparateTiles t) (l : W ≃ U) (v : J → K)
    (hv : ∀ i j, (u (v i)).label j = l ((t i).label j)) :
    Function.Injective v := by
  intro i j e
  by_contra ne
  have h (k) : (t i).label k = (t j).label k := by
    apply l.injective
    rw [←hv,←hv,e]
  let w := ∑ k : Idx, (Pi.single k (1:ℝ) : Vec)
  have hw (k) : 0 < w k := by simp [w,Finset.sum_apply,Pi.single_apply]
  apply sep i j ne w w hw hw
  unfold w
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [←(t i).col,←(t j).col,h]

variable {V : Type} {P : Pairing V} {A : V → Realization.Gram}
    {z : Compatible P A} {δ : MetricSpace (Glued z)}
    {p : wallRegion n → Glued z} {q : wallRegion m → Glued z}
    (C : Kojima.Chamber z δ m q)

private theorem push_label (hn : WallNormals n) (y : Tile n) (x : BlockLift z q)
    (g : wallRegion n ≃ₜ wallRegion m) (l : W ≃ U)
    (he : y.A = A x.base)
    (walls : ∀ i r, r.val ∈ plane (n i) ↔ (g r).val ∈ plane (m (l i)))
    (points : ∀ (r : Piece y.A) (s : Piece (A x.base)), r.val = s.val →
      g (blockLift hn y r) = x.f s) (i : Idx) :
    (C.tile x).label i = l (y.label i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  let r : Piece y.A := ⟨_,(corner_mem _ hj.symm).1⟩
  let s : Piece (A x.base) := ⟨r.val,by rw [←he]; exact r.property⟩
  have hz : (blockLift hn y r).val ∈ plane (n (y.label i)) :=
    (y.mem_plane hn _ _).mpr ⟨_,rfl,(corner_mem _ hj.symm).2⟩
  have hj' := (walls _ _).mp hz
  rw [points r s rfl,← C.point_eq] at hj'
  have hb : (C.tile x).point C.hn s ∈ plane (m ((C.tile x).label i)) := by
    apply ((C.tile x).mem_plane C.hn _ _).mpr
    refine ⟨_,rfl,?_⟩
    change row (A x.base) r.val i = 0
    rw [←he]
    exact (corner_mem _ hj.symm).2
  by_contra ne
  exact Set.disjoint_left.mp (C.hn.boundary.1 ne) hb hj'

theorem pushed_tree (hn : WallNormals n) (sep : SeparateTiles t) (hp : IsCoveringMap p)
    (f : J → V) (eq : ∀ i, (t i).A = A (f i))
    (proj : ∀ i (r : Piece (t i).A) (s : Piece (A (f i))), r.val = s.val →
      p (blockLift hn (t i) r) = point z (f i) s)
    (x : BlockLift z q) (j : J) (hj : f j = x.base) (σ : Equiv.Perm Idx)
    (tree : ∀ D : Set J, D.Finite → OuterTree t ((t j).label (σ 0)) ((t j).label (σ 1)) D
      ((t j).label (σ 2)) ((t j).label (σ 3))) (B : Set (BlockLift z q)) (hB : B.Finite) :
    OuterTree C.tile ((C.tile x).label (σ 0)) ((C.tile x).label (σ 1)) B
      ((C.tile x).label (σ 2)) ((C.tile x).label (σ 3)) := by
  let y (i) (s : Piece (A (f i))) : wallRegion n :=
    blockLift hn (t i) ⟨s.val,by rw [eq]; exact s.property⟩
  have py (i) (s : Piece (A (f i))) : p (y i s) = point z (f i) s := proj i _ _ rfl
  let r := CFMPA.Kojima.center (A (f j))
  let s : Piece (A x.base) := ⟨r.val,by rw [←hj]; exact r.property⟩
  have hr : point z (f j) r = point z x.base s :=
    congrArg (Quot.mk (Seam z)) (Kojima.Chamber.pair_eq hj (x := r) (y := s) rfl)
  obtain ⟨g,pg⟩ := lift_homeo hp C.cover C.onto (Homeomorph.refl _) (y j r)
  obtain ⟨α,hα,h0⟩ := Family.Deck.transitive C.cover (g (y j r)) (x.f s)
    ((pg _).trans ((py _ _).trans (hr.trans (x.proj _).symm)))
  let G := g.trans α
  obtain ⟨l,hl⟩ := Review.Walls.permute_all hn C.hn G
  let v (i) : BlockLift z q := ⟨f i,G ∘ y i,
    G.continuous.comp ((blockLift_cont _ _).comp (continuous_subtype_val.subtype_mk _)),
    fun z' => (hα _).trans ((pg _).trans (py _ _))⟩
  have e : v j = x := C.equal _ _ r s (Kojima.Chamber.pair_eq hj rfl) h0
  have hv (i k) : (C.tile (v i)).label k = l ((t i).label k) := by
    apply push_label C hn _ _ G l (eq i) hl _ k
    intro r s hh
    exact congrArg (G ∘ blockLift hn (t i)) (Subtype.ext hh)
  have hi := tree_inj sep l v hv
  have ht := (tree _ (hB.preimage hi.injOn)).reindex l v hv
  rw [←hv,←hv,←hv,←hv,e] at ht
  exact ht

end CFMPA.Quant.Axis.Poles
#print axioms CFMPA.Quant.Axis.Poles.pushed_tree
