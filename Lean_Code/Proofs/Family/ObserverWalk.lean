import Lean_Code.Proofs.Family.Observer

/-! R2 Proposition turn:lift. The middle curve is a shortened edge
in the aligned hyperboloid. End arcs may take any route in their open
half-planes. This includes arbitrary disk choices and both completions.
A moving-endpoint argument lift keeps track of the two offsets. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.Marking Set Filter Topology
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

theorem moving_lift {z w : ℂ} (ht : Triangle z w w) {F : I × I → ℂ}
    (hc : Continuous F) (hn : ∀ i, F i ≠ 0)
    (hl : ∀ s, 0 < (F (s,0)/z).re) (hr : ∀ s, 0 < (F (s,1)/w).re)
    (hm : ∀ u, Sector z w (F (0,u))) (s : I) :
    variation (fun u => F (s,u)) = (w/z).arg + (F (s,1)/w).arg - (F (s,0)/z).arg := by
  have ha : Continuous (fun s => (F (s,0)/z).arg) :=
    Complex.continuousOn_arg.comp_continuous
      ((hc.comp (continuous_id.prodMk continuous_const)).div_const _)
      (fun s => Complex.mem_slitPlane_iff.mpr (Or.inl (hl s)))
  have hb : Continuous (fun s => (F (s,1)/w).arg) :=
    Complex.continuousOn_arg.comp_continuous
      ((hc.comp (continuous_id.prodMk continuous_const)).div_const _)
      (fun s => Complex.mem_slitPlane_iff.mpr (Or.inl (hr s)))
  let f (s : I) := variation (fun u => F (s,u))
  let g (s : I) := (w/z).arg + (F (s,1)/w).arg - (F (s,0)/z).arg
  have eq : f = g := by
    refine lifted_swap (continuous_variation hc hn)
      ((continuous_const.add hb).sub ha) ?_ 0 ?_
    · intro s
      unfold f g
      rw [variation_angle (γ := fun u => F (s,u)) (hc.comp (continuous_const.prodMk continuous_id)) (fun _ => hn _),
        Angle.coe_sub,Angle.coe_add,Complex.arg_div_coe_angle ht.middle ht.left,
        Complex.arg_div_coe_angle (hn _) ht.middle,Complex.arg_div_coe_angle (hn _) ht.left]
      abel
    · unfold f g
      rw [variation_slit (γ := fun u => F (0,u)) ht.left (hc.comp (continuous_const.prodMk continuous_id))
        (fun u => ht.slit_of_sector (hm u))]
      exact congrArg (· - (F (0,0)/z).arg) (ht.sector (hm 1)).cocycle.symm
  exact congrFun eq s

variable (p : Poles n a b)

structure Trim (outer : Set H) (c d : W) (e : I → H) : Prop where
  cont : Continuous e
  deep : ∀ u, e u ∈ outer
  chamber : ∀ u, e u ∈ wallRegion p.vec
  segment : ∀ u, ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 < r+s ∧
    (e u).val = r • p.vec c + s • p.vec d
  left : e 0 ∈ plane (p.vec c)
  right : e 1 ∈ plane (p.vec d)

inductive Viewed (t : J → Tile n) (outer : Set H) (o : H) :
    W → W → ∀ {x y : ℂ}, Path x y → Prop
  | start {c d x u v y} {l : Path x u} {m : Path u v} {r : Path v y} {e : I → H}
      (f : FaceAt t a b c d d) (he : p.Trim outer c d e)
      (hl : ∀ i, 0 < (l i / p.z c).re)
      (hm : ∀ i, m i = p.view o (e i))
      (hr : ∀ i, 0 < (r i / p.z d).re) :
      Viewed t outer o c d ((l.trans m).trans r)
  | split {c w d x v y} {γ : Path x v} {η : Path v y}
      (f : FaceAt t a b c w d)
      (l : Viewed t outer o c w γ) (r : Viewed t outer o w d η) :
      Viewed t outer o c d (γ.trans η)

def Clear (outer : Set H) (o : H) :=
  ∀ s : I, ∀ x ∈ outer, x ∈ wallRegion p.vec → rayOf (endVec (arc s mid o) x) ≠ 0

variable {outer : Set H} {o : H}

theorem along_viewed (g : Tiled t a b) (ho : p.Inside o) (clear : p.Clear outer o)
    {x y} {γ : Path x y} (h : p.Viewed t outer o c d γ) : (∀ u, γ u ≠ 0) ∧
    variation γ = (p.z d/p.z c).arg + (y/p.z d).arg - (x/p.z c).arg := by
  induction h with
  | @start c d x u v y l m r e f he hl hm hr =>
    let F (i : I × I) := p.view (arc i.1 mid o) (e i.2)
    have hne (i : I × I) := clear i.1 (e i.2) (he.deep _) (he.chamber _)
    have hc : Continuous F := p.view_cont ((arc_cont o).comp continuous_fst)
      (he.cont.comp continuous_snd) hne
    have hn (i) : F i ≠ 0 := p.view_ne (hne i)
    have eq (s : I) : F (1,s) = m s := by simp [F,arc_one,hm]
    have hm' : (fun s => F (1,s)) = m := funext eq
    have ht : Triangle (p.z c) (p.z d) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
    have hs (i) : Sector (p.z c) (p.z d) (F (0,i)) := by
      obtain ⟨r,s,hr,hs,h,e⟩ := he.segment i
      simp only [F,arc_zero,view_mid,e]
      exact p.edge g f hr hs h
    have hvar := moving_lift ht hc hn
      (fun s => p.wall_re g.hn f.1 (p.arc_inside g.hn ho s) he.left)
      (fun s => p.wall_re g.hn f.2.1 (p.arc_inside g.hn ho s) he.right) hs 1
    rw [hm',eq,eq,Path.source,Path.target] at hvar
    have sl (i) := Complex.mem_slitPlane_iff.mpr (Or.inl (hl i))
    have sr (i) := Complex.mem_slitPlane_iff.mpr (Or.inl (hr i))
    have hl' (i) : l i ≠ 0 := fun h => Complex.slitPlane_ne_zero (sl i) (by simp [h])
    have hr' (i) : r i ≠ 0 := fun h => Complex.slitPlane_ne_zero (sr i) (by simp [h])
    have hn' (i) : m i ≠ 0 := (eq i) ▸ hn (1,i)
    refine ⟨trans_ne _ _ (trans_ne _ _ hl' hn') hr',?_⟩
    rw [variation_trans _ _ (trans_ne _ _ hl' hn') hr',variation_trans _ _ hl' hn',
      variation_slit ht.left l.continuous sl,variation_slit ht.middle r.continuous sr]
    simp only [Path.source,Path.target]
    linarith
  | @split c w d x v y γ η f _ _ hl hr =>
    have ht : Triangle (p.z c) (p.z w) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
    refine ⟨trans_ne _ _ hl.1 hr.1,?_⟩
    rw [variation_trans _ _ hl.1 hr.1,hl.2,hr.2]
    linarith [ht.cocycle]

theorem complete_viewed (g : Tiled t a b) (ho : p.Inside o) (clear : p.Clear outer o)
    (f : FaceAt t a b c d d) {γ : Path (p.z c) (p.z d)} (h : p.Viewed t outer o c d γ) :
    (∀ u, γ u ≠ 0) ∧ variation γ = (p.z d/p.z c).arg ∧ |variation γ| < π := by
  have ht : Triangle (p.z c) (p.z d) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
  obtain ⟨hne,eq⟩ := p.along_viewed g ho clear h
  simp [div_self ht.left,div_self ht.middle] at eq
  exact ⟨hne,eq,eq.symm ▸ ht.arg_short⟩

theorem clear_eventually (hn : WallNormals n) (ho : p.Inside o)
    (O : ℕ → Set H) (ex : ∀ C : Set H, IsCompact C →
      ∀ᶠ j in atTop, Disjoint (C ∩ wallRegion p.vec) (O j)) :
    ∀ᶠ j in atTop, p.Clear (O j) o := by
  obtain ⟨R,hR⟩ := p.uniform_cutoff o
  filter_upwards [ex _ (compact_height R)] with j hj
  intro s x hx hK
  have h : R < x.val 0 := lt_of_not_ge fun h => Set.disjoint_left.mp hj ⟨h,hK⟩ hx
  exact p.long_ray (p.arc_inside hn ho s) hK ((hR s).trans_lt h)

end CFMPA.Quant.Axis.Poles
