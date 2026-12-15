import Lean_Code.Proofs.Descent.Interpolation
import Lean_Code.Foundations.Descent.TileCover

/-! R2, 1848–1851. Develop the quotient of *lifted* tiles into the
wall region. The assignment of labelled lateral faces stays fixed.
An injectivity argument must use the prescribed partner across each
incident face, not an arbitrary matching tile. -/
noncomputable section
namespace CFMPA.Descent.Development
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology
variable {W J : Type} {n : W → V4} {t : J → Tile n} {P : Pairing J}

def Shares (P : Pairing J) (t : J → Tile n) : Prop :=
  ∀ j i l, l ≠ i → (t (P.mate j i)).label (P.label j i l) = (t j).label l

def compatible (sp : Shares P t) : Compatible P (fun j => (t j).A) :=
  fun j i => Tile.matchesShared (sp j i)

variable (hn : WallNormals n) (sp : Shares P t)

theorem seam {x y : Pieces (fun j => (t j).A)}
    (h : Seam (compatible sp) x y) :
    (t x.1).point hn x.2 = (t y.1).point hn y.2 := by
  cases h with
  | face j i u =>
    exact (Tile.seam hn (sp j i) _ _ u.property.2 rfl).symm

def liftPoint (x : Pieces (fun j => (t j).A)) : wallRegion n :=
  ⟨(t x.1).point hn x.2,(t x.1).mem hn x.2⟩

def develop : Glued (compatible sp) → wallRegion n :=
  Quot.lift (liftPoint hn) (fun _ _ h => Subtype.ext (seam hn sp h))

theorem develop_point (j : J) (x : Piece (t j).A) :
    (develop hn sp (point (compatible sp) j x)).val = (t j).point hn x := rfl

theorem continuous_tile (j : J) : Continuous ((t j).point hn) :=
  ((t j).F.continuous_of_finiteDimensional.comp
    (Hyperbolic.continuous_normalize (t j).A)).subtype_mk _

theorem continuous_develop : Continuous (develop hn sp) := by
  apply continuous_quot_lift
  apply continuous_sigma_iff.mpr
  intro j
  exact (continuous_tile (t := t) hn j).subtype_mk _

theorem boundary (z : Glued (compatible sp)) :
    (develop hn sp z).val ∈ frontier (wallRegion n) ↔ z ∈ Spec.boundary (compatible sp) := by
  obtain ⟨⟨j,x⟩,rfl⟩ := Quot.exists_rep z
  change (t j).point hn x ∈ frontier (wallRegion n) ↔
    point (compatible sp) j x ∈ Spec.boundary (compatible sp)
  rw [hn.frontier,Set.mem_iUnion,point_boundary]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := ((t j).mem_plane hn x i).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨_,((t j).mem_plane hn x _).mpr ⟨k,rfl,hk⟩⟩

theorem develop_tile_dist (j : J) (x y : Piece (t j).A) :
    hypDist (develop hn sp (point (compatible sp) j x)).val
      (develop hn sp (point (compatible sp) j y)).val =
        Hyperbolic.distance (t j).A x.val y.val := (t j).dist_point hn _ _

variable (ha : ∀ j, Ordinary (t j).A) (sep : SeparateTiles t)
  (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))

include lf in
theorem closed_develop : IsClosedMap (develop hn sp) := by
  intro C hc
  let S (j : J) := (t j).point hn '' ((point (compatible sp) j) ⁻¹' C)
  have shut (j : J) : IsClosed (S j) := by
    have cp : Continuous (point (compatible sp) j) := continuous_quot_mk.comp continuous_sigmaMk
    exact ((hc.preimage cp).isCompact.image (continuous_tile hn j)).isClosed
  have localS : LocallyFinite S := lf.subset fun _ => Set.image_subset_range _ _
  have eq : develop hn sp '' C = Subtype.val ⁻¹' (⋃ j, S j) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨⟨j,x⟩,rfl⟩ := Quot.exists_rep u
      exact Set.mem_iUnion.mpr ⟨j,x,hu,rfl⟩
    · intro hz
      obtain ⟨j,x,hx,he⟩ := Set.mem_iUnion.mp hz
      exact ⟨point (compatible sp) j x,hx,Subtype.ext he⟩
  rw [eq]
  exact (localS.isClosed_iUnion shut).preimage continuous_subtype_val

theorem other (j : J) (i : Idx) (sp : Shares P t) : j ≠ P.mate j i := by
  intro e
  have fix (l : Idx) (h : l ≠ i) : P.label j i l = l := by
    apply (t j).inj
    have he := sp j i l h
    rwa [← e] at he
  have ne := (P.free j i).resolve_left (not_not.mpr e.symm)
  exact ne ((P.label j i).injective (fix _ ne))

include ha sep sp in
theorem opposite (j : J) (i : Idx) :
    (t j).coord (ha j) (n ((t (P.mate j i)).label (P.label j i i))) i < 0 := by
  let k := P.mate j i
  let σ := P.label j i
  have ne : j ≠ k := other j i sp
  have h : ∀ l, l ≠ i → (t k).label (σ l) = (t j).label l := sp j i
  let w := (t j).coord (ha j) (n ((t k).label (σ i)))
  have nonzero : w i ≠ 0 := by
    intro hz
    have e := coord_across (ha j) (ha k) h (n ((t j).label i)) i
    unfold w at hz
    simp [Tile.coord_col,hz] at e
  by_contra! hle
  have pos : 0 < w i := hle.lt_of_ne (Ne.symm nonzero)
  let v : Vec := fun l => if σ.symm l = i then 1 else 1 + |w (σ.symm l)|
  have pv (l) : 0 < v l := by unfold v;split <;> positivity
  let z := (t k).F v
  have eq : (t k).coord (ha k) z = v := ((t k).basis (ha k)).symm_apply_apply _
  have pz (l) : 0 < (t j).coord (ha j) z l := by
    rw [coord_across (ha j) (ha k) h,eq]
    change 0 < (if l = i then 0 else v (σ l)) + v (σ i) * w l
    by_cases e : l = i
    · subst l;simpa [v] using pos
    simp [v,e]
    linarith [neg_le_abs (w l)]
  exact sep j k ne _ _ pz pv (((t j).basis (ha j)).apply_symm_apply _)

include ha sep sp in
theorem fill (z : V4) (C : Set J)
    (fin : C.Finite) (ne : C.Nonempty)
    (mem : ∀ j ∈ C, ∀ i, 0 ≤ (t j).coord (ha j) z i)
    (step : ∀ j ∈ C, ∀ i, (t j).coord (ha j) z i = 0 → P.mate j i ∈ C) :
    ∀ᶠ u in 𝓝 z, ∃ j ∈ C, ∀ i, 0 ≤ (t j).coord (ha j) u i := by
  letI : Finite C := fin.to_subtype
  letI : Nonempty C := ne.to_subtype
  let F (k : C) := (t k.val).coord (ha k.val)
  let A (k : C) := {i | F k z i = 0}
  have pair (k : C) (i : Idx) (hi : i ∈ A k) : ∃ (j : C) (σ : Equiv.Perm Idx),
      (∀ l, l ∈ A k ↔ σ l ∈ A j) ∧ (∀ x, F k x i = 0 → ∀ l, F j x (σ l) = F k x l) ∧
        ∀ x, F k x i ≤ 0 → 0 ≤ F j x (σ i) := by
    let j := P.mate k.val i
    let σ := P.label k.val i
    have hf := sp k.val i
    have hs := opposite sp ha sep k.val i
    have hj := step k.val k.property i hi
    obtain ⟨h0,h1⟩ := coord_side (g := ha j) hf hs
    exact ⟨⟨j,hj⟩,σ,fun l => by change F k z l = 0 ↔ (t j).coord (ha j) z (σ l) = 0; rw [h0 z hi l],h0,h1⟩
  have H : ∀ᶠ u in 𝓝 z, ∀ k i, i ∉ A k → 0 < F k u i := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    by_cases h : i ∈ A k
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have pos : 0 < F k z i := (mem _ k.property i).lt_of_ne (Ne.symm h)
    have co : Continuous (fun x => F k x i) :=
      (continuous_apply i).comp (F k).toLinearMap.continuous_of_finiteDimensional
    exact ((co.tendsto z).eventually (eventually_gt_nhds pos)).mono fun _ e _ => e
  filter_upwards [H] with u hu
  obtain ⟨k,hk⟩ := cone_union F A pair u
  refine ⟨k.val,k.property,fun i => ?_⟩
  by_cases h : i ∈ A k
  · exact hk i h
  exact (hu k i h).le

include ha sep lf in
theorem injective : Function.Injective (develop hn sp) := by
  intro u v e
  obtain ⟨⟨j,x⟩,rfl⟩ := Quot.exists_rep u
  obtain ⟨⟨k,y⟩,rfl⟩ := Quot.exists_rep v
  let c := compatible sp
  let z := (t j).point hn x
  have ey : z = (t k).point hn y := congrArg Subtype.val e
  let C := {m : J | ∃ a : Piece (t m).A, (t m).point hn a = z ∧ point c m a = point c j x}
  have mem (m) (hm : m ∈ C) : z ∈ Set.range ((t m).point hn) := by
    obtain ⟨a,h,_⟩ := hm
    exact ⟨a,h⟩
  have fin : C.Finite := (lf.point_finite z).subset fun m h => mem m h
  have hz : z ∈ wallRegion n := (t j).mem hn x
  have H (m) (hm : m ∈ C) := ((t m).mem_range (ha m) hn hz).mp (mem m hm)
  have step : ∀ m ∈ C, ∀ i, (t m).coord (ha m) z.val i = 0 → P.mate m i ∈ C := by
    rintro m ⟨a,h,eq⟩ i hi
    rw [← h,Tile.coord_point] at hi
    have zero : a.val i = 0 := (mul_eq_zero.mp hi).resolve_left (Frame.scale_pos a.property).ne'
    let b : Face (t m).A i := ⟨a.val,a.property,zero⟩
    let d : Piece (t (P.mate m i)).A :=
      ⟨((c m i).faceEquiv b).val,((c m i).faceEquiv b).property.1⟩
    exact ⟨d,(Tile.seam hn (sp m i) a d zero rfl).trans h,(glued_pair c m i b).symm.trans eq⟩
  have nb := fill sp ha sep z.val C fin ⟨j,x,rfl,rfl⟩ H step
  obtain ⟨w,⟨m,hm,hw⟩,hk⟩ := point_in_cone _
    (((t k).mem_range (ha k) hn hz).mp ⟨y,ey.symm⟩) nb
  have hkm := sep.open_closed ha hk hw
  have km : k ∈ C := hkm.symm ▸ hm
  obtain ⟨b,hb,eq⟩ := km
  have by' := (t k).point_injective (ha k) hn (hb.trans ey)
  subst b
  exact eq.symm

include ha sep lf in
theorem surjective [Nonempty J] : Function.Surjective (develop hn sp) := by
  intro z
  have pp : PairedTiles t := fun j i => ⟨_,_,other j i sp,sp j i⟩
  obtain ⟨j,x,hx⟩ := cover_tiles (across_of_paired ha pp sep) hn lf z.val z.property
  exact ⟨point (compatible sp) j x,Subtype.ext hx⟩

include ha sep lf in
theorem global [Nonempty J] :
    ∃ h : Glued (compatible sp) ≃ₜ wallRegion n,
      (∀ j x, (h (point (compatible sp) j x)).val = (t j).point hn x) ∧
      ∀ z, (h z).val ∈ frontier (wallRegion n) ↔ z ∈ Spec.boundary (compatible sp) := by
  have bij : Function.Bijective (develop hn sp) :=
    ⟨injective hn sp ha sep lf,surjective hn sp ha sep lf⟩
  exact ⟨(Equiv.ofBijective _ bij).toHomeomorphOfContinuousClosed
    (continuous_develop hn sp) (closed_develop hn sp lf),develop_point hn sp,boundary hn sp⟩

end CFMPA.Descent.Development
