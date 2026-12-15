import Lean_Code.Proofs.Cover.Exhaust

/-! R2 §3. Every closed cell meeting one stage is present at the next.
Index by actual supports, without repeated occurrences at later stages. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Filter Set
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {U : Type} [Fintype U] {A : Flags.Pairing U} {src dst : Stage A}


def supports (src : Stage A) := Set.range fun c : src.Cell => support src c.val

theorem finite_supports (src : Stage A) : (supports src).Finite := finite_range _

theorem support_step (g : Stage.Link src dst) (b : Tet src.V) :
    support dst (g.inc ∘ b) = support src b :=
  congrArg Set.range (funext fun i => g.code (b i))

def StarAt (src : Stage A) (a b : ℕ) (D : Set (Set ℕ)) : Prop :=
  ∃ u v : src.V, src.code u = a ∧ src.code v = b ∧ Ball.inner src.ball u v ∧
    ∀ c ∈ src.ball.blocks, contains c u v → support src c ∈ D

theorem StarAt.step (g : Stage.Link src dst) {a b : ℕ} {D : Set (Set ℕ)}
    (h : StarAt src a b D) : StarAt dst a b D := by
  obtain ⟨u,v,rfl,rfl,hi,hold⟩ := h
  obtain ⟨t,ht,huv⟩ := hi.2.1
  refine ⟨g.inc u,g.inc v,g.code _,g.code _,g.inner hi.1 ht huv,?_⟩
  intro c hc hp
  have hm : c ∈ dst.ball.blocks.filter (fun t => contains t (g.inc u) (g.inc v)) :=
    Finset.mem_filter.mpr ⟨hc,hp⟩
  rw [blocks_stable g hi] at hm
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hd,hp'⟩ := Finset.mem_filter.mp hd
  rw [support_step]
  exact hold _ hd hp'

variable (s : Layers.Series A)

theorem supports_mono : Monotone (fun n => supports (s.stage n)) := by
  apply monotone_nat_of_le_succ
  rintro n S ⟨c,rfl⟩
  exact ⟨(s.next n).toLink.lift c,support_step _ c.val⟩

theorem support_early {n m} {x : ↥(K s)} (h : x ∈ layer s n) {S}
    (hs : S ∈ supports (s.stage m)) (hx : x.val ∈ cell S) :
    S ∈ supports (s.stage (n+1)) := by
  rcases le_total m (n+1) with le|le
  · exact supports_mono s le hs
  obtain ⟨c,hc,hx'⟩ := h
  obtain ⟨a,b,ne,ha,hb⟩ := two_positive hx'.1
  obtain ⟨i,rfl⟩ := hx'.2 a ha.ne'
  obtain ⟨j,rfl⟩ := hx'.2 b hb.ne'
  let a := (s.stage n).code (c i)
  let b := (s.stage n).code (c j)
  have st : StarAt (s.stage m) a b (supports (s.stage (n+1))) := by
    clear hs
    induction le with
    | refl =>
      let t := (s.next n).toLink
      exact ⟨t.inc (c i),t.inc (c j),t.code _,t.code _,
        t.inner (fun e => ne (congrArg (s.stage n).code e)) hc ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,
        fun d hd _ => ⟨⟨d,hd⟩,rfl⟩⟩
    | @step k _ ih => exact ih.step (s.next k).toLink
  obtain ⟨u,v,hu,hv,_,hit⟩ := st
  obtain ⟨d,rfl⟩ := hs
  obtain ⟨k,hk⟩ := hx.2 _ ha.ne'
  obtain ⟨l,hl⟩ := hx.2 _ hb.ne'
  exact hit d.val d.property ⟨⟨k,(s.stage m).code.injective (hk.trans hu.symm)⟩,
    ⟨l,(s.stage m).code.injective (hl.trans hv.symm)⟩⟩

/-- A closed face imposes zeros off a chosen subset. Truncation faces
impose in addition the upper bound as an equality at one vertex.
Including empty intersections is harmless for local finiteness. -/
def closedFaces (S : Set ℕ) : Set (Set Point) :=
  cell '' (𝒫 S) ∪ (fun z : Set ℕ × ℕ => panel z.1 z.2) '' ((𝒫 S) ×ˢ S)

def family (src : Stage A) : Set (Set Point) := ⋃ S ∈ supports src, closedFaces S

theorem finite_family (src : Stage A) : (family src).Finite := by
  apply (finite_supports src).biUnion
  rintro _ ⟨c,rfl⟩
  have h : (support src c.val).Finite := finite_range _
  exact (h.powerset.image _).union ((h.powerset.prod h).image _)

theorem face_sub {S F} (h : F ∈ closedFaces S) : F ⊆ cell S := by
  rcases h with ⟨T,ht,rfl⟩|⟨⟨T,v⟩,⟨ht,_⟩,rfl⟩
  · exact fun _ hh => ⟨hh.1,fun i hi => ht (hh.2 i hi)⟩
  exact fun _ hh => ⟨hh.1.1,fun i hi => ht (hh.1.2 i hi)⟩

theorem family_sub {F} (h : F ∈ family src) : F ⊆ solid src := by
  obtain ⟨S,⟨c,rfl⟩,hf⟩ := mem_iUnion₂.mp h
  exact fun _ hx => ⟨_,c.property,face_sub hf hx⟩

def cells := ⋃ n, family (s.stage n)

def locus (c : ↥(cells s)) : Set ↥(K s) := Subtype.val ⁻¹' c.val

theorem meets {c : ↥(cells s)} {x : ↥(K s)} {n}
    (hc : x ∈ locus s c) (hx : x ∈ layer s n) : c.val ∈ family (s.stage (n+1)) := by
  obtain ⟨m,hm⟩ := mem_iUnion.mp c.property
  obtain ⟨S,hs,hf⟩ := mem_iUnion₂.mp hm
  exact mem_biUnion (support_early s hx hs (face_sub hf hc)) hf

theorem layer_finite (n) : {c | (locus s c ∩ layer s n).Nonempty}.Finite := by
  refine ((finite_family (s.stage (n+1))).preimage injOn_subtype_val).subset ?_
  rintro c ⟨x,hc,hx⟩
  exact meets s hc hx

theorem locally_finite : LocallyFinite (locus s) := by
  intro x
  obtain ⟨n,hx⟩ := fills s x
  exact ⟨layer s (n+1),mem_interior_iff_mem_nhds.mp (interior_step s n hx),layer_finite s _⟩

theorem compact_cells {C : Set ↥(K s)} (hc : IsCompact C) :
    {c | (locus s c ∩ C).Nonempty}.Finite ∧
    ∀ᶠ n in atTop, ∀ c, (locus s c ∩ C).Nonempty →
      c.val ∈ family (s.stage n) ∧ ∀ d, (locus s c ∩ locus s d).Nonempty →
        d.val ∈ family (s.stage n) := by
  obtain ⟨m,hm⟩ := (compact_eventually s hc).exists
  have sub : C ⊆ layer s m := hm.trans interior_subset
  refine ⟨(layer_finite s m).subset (fun _ h => h.mono (inter_subset_inter (Subset.refl _) sub)),?_⟩
  filter_upwards [eventually_ge_atTop (m+2)] with n hn
  rintro c ⟨x,hx,hxc⟩
  have he := meets s hx (sub hxc)
  have later {k F} (h : k ≤ n) (hf : F ∈ family (s.stage k)) : F ∈ family (s.stage n) := by
    obtain ⟨S,hs,hf⟩ := mem_iUnion₂.mp hf
    exact mem_biUnion (supports_mono s h hs) hf
  refine ⟨later (by omega) he,?_⟩
  rintro d ⟨z,hzc,hzd⟩
  have hz : z ∈ layer s (m+1) := family_sub he hzc
  exact later hn (meets s hzd hz)

end CFMPA.Cover.Truncated

