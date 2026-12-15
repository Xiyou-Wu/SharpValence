import Lean_Code.Proofs.Global.BentSwing

/-! R2 §4. Observer variations for all bounded marked arcs. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.Marking Set Filter Topology
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

variable (p : Poles n a b) {o : H}
theorem along_bent (g : Tiled t a b) (ho : p.Inside o) {D : Set J}
    {β B : ℝ} (hb : 1 < β) (gap : ∀ j i k, i ≠ k → β ≤ Realization.edge (t j).A i k)
    (clear : p.Clear (tube (p.outer t g.hn D) (width β B)) o)
    {x y} {γ : Path x y} (h : p.BentViewed t D B o c d γ) : (∀ u, γ u ≠ 0) ∧
    variation γ = (p.z d/p.z c).arg + (y/p.z d).arg - (x/p.z c).arg := by
  induction h with
  | @start c d x u v y l m r e f he hl hm hr =>
    obtain ⟨U,hU,hch,hleft,hright,hend,hstart,hdeep⟩ := p.swing g hb gap he
    let F (i : I × I) := p.view (arc i.1 mid o) (U i)
    have hne (i : I × I) := clear i.1 (U i) (hdeep i) (hch i)
    have hc : Continuous F := p.view_cont ((arc_cont o).comp continuous_fst) hU hne
    have hn (i) : F i ≠ 0 := p.view_ne (hne i)
    have eq (s : I) : F (1,s) = m s := by simp [F,arc_one,hm,hend]
    have hm' : (fun s => F (1,s)) = m := funext eq
    have ht : Triangle (p.z c) (p.z d) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
    have hs (i) : Sector (p.z c) (p.z d) (F (0,i)) := by
      obtain ⟨r,s,hr,hs,h,e⟩ := hstart i
      simp only [F,arc_zero,view_mid,e]
      exact p.edge g f hr hs h
    have hvar := moving_lift ht hc hn
      (fun s => p.wall_re g.hn f.1 (p.arc_inside g.hn ho s) (hleft s))
      (fun s => p.wall_re g.hn f.2.1 (p.arc_inside g.hn ho s) (hright s)) hs 1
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


theorem bent_turns (g : Tiled t a b) (ho : p.Inside o)
    {β B : ℝ} (hb : 1 < β) (gap : ∀ j i k, i ≠ k → β ≤ Realization.edge (t j).A i k)
    (_hB : 1 ≤ B) (D : ℕ → Set J) (seen : ∀ j, ∀ᶠ k in atTop, j ∈ D k) :
    ∀ᶠ k in atTop, ∀ {c d}, FaceAt t a b c d d → ∀ {γ : Path (p.z c) (p.z d)},
      p.BentViewed t (D k) B o c d γ → (∀ u, γ u ≠ 0) ∧ variation γ = (p.z d/p.z c).arg ∧
      |variation γ| < π := by
  filter_upwards [p.clear_tube g ho D seen (width β B)] with k clear
  intro c d f γ h
  have ht : Triangle (p.z c) (p.z d) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
  obtain ⟨hne,eq⟩ := p.along_bent g ho hb gap clear h
  simp [div_self ht.left,div_self ht.middle] at eq
  exact ⟨hne,eq,eq.symm ▸ ht.arg_short⟩

end CFMPA.Quant.Axis.Poles
