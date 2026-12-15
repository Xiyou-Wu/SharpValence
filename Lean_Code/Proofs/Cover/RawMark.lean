import Lean_Code.Proofs.Cover.Raw
import Lean_Code.Proofs.Global.Bent

/-! R2 §4. In any original marking, all raw edges have a common
diameter bound. Their endpoints lie on the two designated walls. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} (w : Tower Q)


variable {w} {n : V → V4} {J : Type} {t : J → Tile n} {q : w.names ≃ V}
    {e : w.body ≃ₜ wallRegion n} {B : ℝ} {a b u v : V} {m : ℕ}

structure Mounted (w : Tower Q) (q : w.names ≃ V) (e : w.body ≃ₜ wallRegion n)
    (t : J → Tile n) (B : ℝ) : Prop where
  mark : (w.labeling q).Marked t
  walls : ∀ i (x : w.body), x.val i.val = 2/3 ↔ (e x).val ∈ plane (n (q i))
  bound : ∀ l x y, (w.labeling q).atRim l x y → ∀ z ∈ w.edgeSet q x y,
    ∀ z' ∈ w.edgeSet q x y, -lorentz (e z).val.val (e z').val.val ≤ B

def align (e : w.body ≃ₜ wallRegion n) (p : Poles n a b) (hn : WallNormals n) (z : w.body) :=
  p.alignment hn (e z).val

theorem align_wall (M : w.Mounted q e t B) (p : Poles n a b) (hn : WallNormals n) (z : w.body)
    (h : z.val (q.symm u).val = 2/3) : align e p hn z ∈ plane (p.vec u) := by
  have he := (M.walls _ z).mp h
  rw [q.apply_symm_apply] at he
  exact (p.iso (e z).val.val (n u)).trans he

theorem align_inside (p : Poles n a b) (hn : WallNormals n) (z : w.body) :
    align e p hn z ∈ wallRegion p.vec := fun i =>
  (p.iso (e z).val.val (n i)).trans_le ((e z).property _)

theorem bent (M : w.Mounted q e t B) (p : Poles n a b) (hn : WallNormals n)
    (hr : (w.labeling q).atRim (m+1) u v) {f} (h : w.Raw q u v f) :
    p.Bent t ((w.labeling q).oldTiles t m) B u v (align e p hn ∘ f) := by
  refine ⟨(p.alignment hn).continuous.comp (e.continuous.comp h.cont).subtype_val,
    fun _ => align_inside _ _ _,align_wall M p hn _ h.first,align_wall M p hn _ h.last,
    fun i j => ?_,hr.tile M.mark⟩
  exact (congrArg Neg.neg (p.iso _ _)).trans_le (M.bound _ _ _ hr _ (h.runs i) _ (h.runs j))

theorem raw_clear (q : w.names ≃ V) (e : w.body ≃ₜ wallRegion n) (p : Poles n a b)
    (hn : WallNormals n) {o : H} (ho : p.Inside o) : ∀ᶠ l in atTop,
    ∀ u v, (w.labeling q).atRim (l+1) u v → ∀ z ∈ w.edgeSet q u v,
    Winding.rayOf (Poles.endVec o (align e p hn z)) ≠ 0 := by
  let O (l : ℕ) := {x : H | ∃ u v, (w.labeling q).atRim (l+1) u v ∧
    ∃ z ∈ w.edgeSet q u v, align e p hn z = x}
  have clear : ∀ᶠ l in atTop, p.Clear (O l) o := by
    refine p.clear_eventually hn ho O fun C hc => ?_
    filter_upwards [raw_escape (q := q) e _ ((p.alignment hn).isCompact_preimage.mpr hc)] with m hm
    apply Set.disjoint_left.mpr
    rintro _ ⟨hx,_⟩ ⟨u,v,hr,z,hz,rfl⟩
    exact hm _ _ hr z hz hx
  filter_upwards [clear] with m hm
  intro u v hr z hz
  simpa only [arc_one] using hm 1 _ ⟨u,v,hr,z,hz,rfl⟩ (align_inside p hn z)

end CFMPA.Quant.Physical.Tower

