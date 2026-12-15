import Lean_Code.Proofs.Sharp.Mate

/-! R2 Lemma 7.2. Pass from side parametrizations of the triangles to
the lifting germs used in the proof of openness. The interval parameter
is chosen once per paired abstract side. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped unitInterval Classical
variable {X F : Type} {t : F → Triangle} {β : F → Plane → X}

/-- A triangle may be incident to itself. Only the local side darts
and the interior points within a single lifted triangle are separated. -/
structure SideAtlas (t : F → Triangle) (β : F → Plane → X) where
  mate : Equiv.Perm (Dart F)
  free : ∀ j, mate j ≠ j
  invol : Function.Involutive mate
  edge : Dart F → I → Plane
  cont : ∀ j, Continuous (edge j)
  sides : ∀ i z, z ∈ frontier (t i).points ↔ ∃ k u, edge (i,k) u = z
  unique : ∀ i k u, u ≠ 0 → u ≠ 1 → ∀ l v, edge (i,l) v = edge (i,k) u →
    (l,v) = (k,u)
  glue : ∀ j u, β (mate j).1 (edge (mate j) u) = β j.1 (edge j u)

theorem side_match (a : SideAtlas t β) (j : Dart F) (u : I) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    ArcMatch (t j.1).points (t (a.mate j).1).points (β j.1) (β (a.mate j).1)
      (a.edge j u) (a.edge (a.mate j) u) := by
  intro V hv
  let l (x : Fin 3 × I) := a.edge (j.1,x.1) x.2
  have hc : Continuous l := continuous_prod_of_discrete_left.mpr fun k => a.cont (j.1,k)
  have H : ∀ᶠ z in 𝓝 (a.edge j u), ∀ x ∈ l ⁻¹' {z},
      x.1 = j.2 ∧ a.edge (a.mate j) x.2 ∈ V := by
    refine hc.isClosedMap.eventually_nhds_fiber _ ?_
    rintro ⟨k,v⟩ hx
    have e := a.unique j.1 j.2 u h0 h1 k v hx
    obtain ⟨hk,hu⟩ := Prod.mk.inj e
    subst k v
    have hp : ∀ᶠ x in 𝓝 (j.2,u), x.1 = j.2 :=
      continuous_fst.continuousAt (x := (j.2,u)) (isOpen_discrete {j.2} |>.mem_nhds rfl)
    exact hp.and (((a.cont (a.mate j)).comp continuous_snd).continuousAt hv)
  filter_upwards [H] with z hz
  intro hf
  obtain ⟨k,v,rfl⟩ := (a.sides _ _).mp hf
  obtain ⟨rfl,hm⟩ := hz (k,v) rfl
  exact ⟨_,hm,(a.sides _ _).mpr ⟨(a.mate j).2,v,rfl⟩,(a.glue j v).symm⟩

theorem paired_of_sides (a : SideAtlas t β) : PairedArcs t β := by
  let K (i : F) := range (fun k => a.edge (i,k) 0) ∪ range (fun k => a.edge (i,k) 1)
  refine ⟨K,fun i => (finite_range _).union (finite_range _),?_⟩
  intro i x hx hn
  obtain ⟨k,u,rfl⟩ := (a.sides _ _).mp hx
  have h0 : u ≠ 0 := fun h => hn (.inl ⟨k,by rw [h]⟩)
  have h1 : u ≠ 1 := fun h => hn (.inr ⟨k,by rw [h]⟩)
  let j := (i,k)
  refine ⟨(a.mate j).1,a.edge (a.mate j) u,(a.sides _ _).mpr ⟨_,u,rfl⟩,?_,
    (a.glue j u).symm,side_match a j u h0 h1,?_⟩
  · by_contra! h
    apply a.free j
    generalize he : a.mate j = b at *
    obtain ⟨l,m⟩ := b
    change i = l ∧ _ at h
    obtain ⟨rfl,h⟩ := h
    exact Prod.ext rfl (congrArg Prod.fst (a.unique i k u h0 h1 m u h.symm))
  · simpa only [a.invol j] using side_match a (a.mate j) u h0 h1

end CFMPA.Sharp
