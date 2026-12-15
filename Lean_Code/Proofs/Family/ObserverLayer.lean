import Lean_Code.Proofs.Family.ObserverWalk
import Lean_Code.Proofs.Descent.Connected

/-! Compact control on the aligned images of all tiles outside a
growing finite window. Realization of any binary detour with leaf
edges incident to these outer tiles. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open Set Filter Topology
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

variable (p : Poles n a b)

theorem aligned_hn (hn : WallNormals n) : WallNormals p.vec := by
  have ht (i : W) : 0 < p.vec i 0 := by
    simpa [mid,lorentz,Frame.pole] using p.mid_inside hn i
  exact ⟨fun i => (p.iso _ _).trans (hn.1 i),fun i j ne =>
    ⟨(p.iso _ _).trans_le (hn.2 _ _ ne).1,add_pos (ht i) (ht j)⟩⟩

def aligned_tile (u : Tile n) : Tile p.vec where
  A := u.A
  F := p.M.mulVecLin.comp u.F
  label := u.label
  col := fun i => congrArg p.M.mulVec (u.col i)
  gram := fun x y => (p.iso _ _).trans (u.gram x y)

def outer (t : J → Tile n) (hn : WallNormals n) (D : Set J) :=
  {x : H | ∃ j ∉ D, x ∈ range ((p.aligned_tile (t j)).point (p.aligned_hn hn))}

theorem clear_outer (g : Tiled t a b) {o : H} (ho : p.Inside o)
    (D : ℕ → Set J) (seen : ∀ j, ∀ᶠ k in atTop, j ∈ D k) :
    ∀ᶠ k in atTop, p.Clear (p.outer t g.hn (D k)) o := by
  apply p.clear_eventually g.hn ho
  intro C hc
  have hv : Continuous (fun x : H => p.M⁻¹.mulVec x.val) :=
    (p.M⁻¹).mulVecLin.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hK := closed_H.isClosedEmbedding_subtypeVal.isCompact_preimage (hc.image hv)
  have ht := g.lf.finite_nonempty_inter_compact hK
  letI := ht.fintype
  filter_upwards [eventually_all.mpr (fun j : ↥ht.toFinset => seen j.val)] with k hk
  apply Set.disjoint_left.mpr
  rintro x ⟨hx,_⟩ ⟨j,hj,y,rfl⟩
  apply hj (hk ⟨j,ht.mem_toFinset.mpr ?_⟩)
  refine ⟨_,⟨y,rfl⟩,_,hx,?_⟩
  change p.M⁻¹.mulVec (p.M.mulVec ((t j).point g.hn y).val) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [p.det]; exact isUnit_one),
    Matrix.one_mulVec]

private theorem supported {m : W → V4} (u : Tile m) (hn : WallNormals m)
    (x : Piece u.A) {i j : Idx} (h : ∀ l, l ≠ i → l ≠ j → x.val l = 0)
    (ne : i ≠ j) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 < r+s ∧
      (u.point hn x).val = r • m (u.label i) + s • m (u.label j) := by
  let y := Realization.normalize u.A x.val
  have hpos (l) : 0 ≤ y l := mul_nonneg (Frame.scale_pos x.property).le (x.property.nonneg l)
  have hz (l) (hi : l ≠ i) (hj : l ≠ j) : y l = 0 := by
    simp [y,Realization.normalize,Realization.scale,h l hi hj]
  have eq : y = y i • (Pi.single i 1 : Vec) + y j • (Pi.single j 1 : Vec) := by
    funext l
    by_cases hi : l = i
    · subst l; simp [ne]
    by_cases hj : l = j
    · subst l; simp [ne.symm]
    simp [hi,hj,hz _ hi hj]
  have hp : 0 < y i + y j := by
    by_contra! h'
    have hi : y i = 0 := by linarith [hpos i,hpos j]
    have hj : y j = 0 := by linarith [hpos i,hpos j]
    rw [hi,hj,zero_smul,zero_smul,add_zero] at eq
    have H := (u.point hn x).property.1
    change lorentz (u.F y) (u.F y) = -1 at H
    rw [eq,map_zero] at H
    norm_num [lorentz] at H
  refine ⟨_,_,hpos i,hpos j,hp,?_⟩
  change u.F y = _
  conv_lhs => rw [eq,map_add,map_smul,map_smul]
  rw [u.col,u.col]

theorem trim_exists (hn : WallNormals n) {D : Set J} {j : J} (hj : j ∉ D)
    {i l : Idx} (ne : i ≠ l) :
    ∃ e, p.Trim (p.outer t hn D) ((t j).label i) ((t j).label l) e := by
  let u := p.aligned_tile (t j)
  let B := u.A
  let v (s : I) := (1-s.val) • Realization.corner B i l + s.val • Realization.corner B l i
  have hv (s : I) : Block B (v s) :=
    CFMPA.Descent.PathMetric.block_convex B (corner_mem B ne).1 (corner_mem B ne.symm).1
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)
  let y (s) : Piece B := ⟨v s,hv s⟩
  have hc : Continuous y := (show Continuous v by unfold v; fun_prop).subtype_mk _
  let hn' := p.aligned_hn hn
  have hu : Continuous (u.point hn') :=
    (u.F.continuous_of_finiteDimensional.comp (Hyperbolic.continuous_normalize u.A)).subtype_mk _
  refine ⟨u.point hn' ∘ y, hu.comp hc,fun s => ⟨j,hj,y s,rfl⟩,fun s => u.mem hn' _,?_,?_,?_⟩
  · intro s
    apply supported u hn' (y s) _ ne
    intro k hi hl
    simp [y,v,Realization.corner,Realization.scale,Realization.ray,hi,hl]
  · apply (u.mem_plane hn' (y 0) _).mpr
    exact ⟨i,rfl,by simpa [y,v] using (corner_mem B ne).2⟩
  · apply (u.mem_plane hn' (y 1) _).mpr
    exact ⟨l,rfl,by simpa [y,v] using (corner_mem B ne.symm).2⟩

inductive OuterTree (t : J → Tile n) (a b : W) (D : Set J) : W → W → Prop
  | start {j : J} {i l : Idx} (hj : j ∉ D) (ne : i ≠ l)
      (hi : Off a b ((t j).label i)) (hl : Off a b ((t j).label l)) :
      OuterTree t a b D ((t j).label i) ((t j).label l)
  | split {c w d : W} (f : FaceAt t a b c w d)
      (left : OuterTree t a b D c w) (right : OuterTree t a b D w d) : OuterTree t a b D c d

theorem viewed_exists (hn : WallNormals n) {o : H} (ho : p.Inside o) {D : Set J}
    (clear : p.Clear (p.outer t hn D) o) (tree : OuterTree t a b D c d) :
    ∃ γ : Path (p.z c) (p.z d), p.Viewed t (p.outer t hn D) o c d γ := by
  induction tree with
  | @start j i l hj ne hi hl =>
    obtain ⟨e,he⟩ := p.trim_exists (t := t) hn hj ne
    have hc : Continuous (p.view o ∘ e) := p.view_cont continuous_const he.cont
      (fun s => by simpa [Descent.Marking.arc_one] using (clear 1 (e s) (he.deep s) (he.chamber s)))
    let m : Path (p.view o (e 0)) (p.view o (e 1)) := ⟨⟨_,hc⟩,rfl,rfl⟩
    refine ⟨_,Viewed.start (m := m) (l := chord _ _) (r := (chord _ _).symm)
      ⟨hi,hl,hl,j,⟨i,rfl⟩,⟨l,rfl⟩,⟨l,rfl⟩⟩ he
      (chord_re (p.wall_re hn hi ho he.left)) (fun _ => rfl) ?_⟩
    exact fun s => chord_re (p.wall_re hn hl ho he.right) (unitInterval.symm s)
  | split f _ _ ih ih' =>
    obtain ⟨γ,h⟩ := ih
    obtain ⟨η,k⟩ := ih'
    exact ⟨_,Viewed.split f h k⟩

end CFMPA.Quant.Axis.Poles
