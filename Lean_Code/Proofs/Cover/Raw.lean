import Lean_Code.Proofs.Cover.Chamber
import Lean_Code.Proofs.Cover.Observers
import Lean_Code.Proofs.Family.ObserverOriginal

/-! R2 §4. A rim edge, shortened before passage to any marked
hyperbolic chamber. Uniform escape holds for all of its points. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} (w : Tower Q)


def series : Layers.Series Q where
  stage := w.stage
  next l := let g := w.step l; ⟨g.toLink,g.layer,g.full,g.done,g.left,g.right⟩

abbrev body := ↥(K w.series)
abbrev names := ↥(vertices w.series)

def name (l) (x : (w.stage l).V) : w.names :=
  ⟨(w.stage l).code x,mem_iUnion.mpr ⟨l,x,rfl⟩⟩

def labeling (q : w.names ≃ V) : w.Address V where
  code l := ⟨fun x => q (w.name l x),fun _ _ h => (w.stage l).code.injective
    (congrArg Subtype.val (q.injective h))⟩
  keep l _ := congrArg q (Subtype.ext ((w.step l).code _))

def edgeSet (q : w.names ≃ V) (x y : V) : Set w.body :=
  {z | z.val ∈ cell {(q.symm x).val,(q.symm y).val}}

structure Raw (q : w.names ≃ V) (x y : V) (f : I → w.body) : Prop where
  cont : Continuous f
  runs : ∀ i, f i ∈ w.edgeSet q x y
  first : (f 0).val (q.symm x).val = 2/3
  last : (f 1).val (q.symm y).val = 2/3

variable {w} {q : w.names ≃ V} {l : ℕ} {u v : V}

theorem piece_of_edge (h : (w.labeling q).atRim l u v) :
    ∃ b : (w.stage l).Cell,
      {(q.symm u).val,(q.symm v).val} ⊆ support (w.stage l) b.val := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  obtain ⟨z,hz⟩ := h
  obtain ⟨b,hb,⟨⟨i,hi⟩,⟨k,hk⟩⟩,_⟩ := hz.1.2.2.2
  refine ⟨⟨b,hb⟩,?_⟩
  change {(q.symm (q (w.name l x))).val,(q.symm (q (w.name l y))).val} ⊆ _
  rw [q.symm_apply_apply,q.symm_apply_apply]
  exact insert_subset ⟨i,congrArg (w.stage l).code hi⟩
    (singleton_subset_iff.mpr ⟨k,congrArg (w.stage l).code hk⟩)

theorem raw_exists (h : (w.labeling q).atRim l u v) :
    ∃ f, w.Raw q u v f := by
  obtain ⟨b,hs⟩ := piece_of_edge h
  let i := (q.symm u).val
  let k := (q.symm v).val
  have ne : i ≠ k := by
    obtain ⟨x,y,h,hx,hy⟩ := h
    exact fun e => h.choose_spec.1.1 ((w.labeling q |>.code l).injective
      (hx.trans ((q.symm.injective (Subtype.ext e)).trans hy.symm)))
  have hi : foot i k ∈ panel {i,k} i := foot_mem (by simp) (by simp) ne
  have hk : foot k i ∈ panel {i,k} k := foot_mem (by simp) (by simp) ne.symm
  let f (t : I) := (1-t.val) • foot i k + t.val • foot k i
  have hf (t) : f t ∈ cell {i,k} := convex_cell _ hi.1 hk.1
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have he (t) : f t ∈ K w.series :=
    mem_iUnion.mpr ⟨l,_,b.property,(hf t).1,fun j hj => hs ((hf t).2 j hj)⟩
  refine ⟨fun t => ⟨_,he t⟩,(show Continuous f by unfold f;fun_prop).subtype_mk _,hf,?_,?_⟩
  · change f 0 i = _
    simpa [f] using hi.2
  change f 1 k = _
  simpa [f] using hk.2

private theorem both {z : Point} {a b : ℕ} (h : z ∈ cell {a,b}) : z a ≠ 0 ∧ z b ≠ 0 := by
  obtain ⟨i,j,ne,hi,hj⟩ := two_positive h.1
  have h1 := h.2 _ hi.ne'
  have h2 := h.2 _ hj.ne'
  simp only [mem_insert_iff,mem_singleton_iff] at h1 h2
  grind

theorem outside (h : (w.labeling q).atRim (l+1) u v) :
    Disjoint (w.edgeSet q u v) (layer w.series l) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  apply Set.disjoint_left.mpr
  rintro z hz ⟨b,hb,hzb⟩
  change z.val ∈ cell {(q.symm (q (w.name (l+1) x))).val,(q.symm (q (w.name (l+1) y))).val} at hz
  rw [q.symm_apply_apply,q.symm_apply_apply] at hz
  obtain ⟨i,hi⟩ := hzb.2 _ (both hz).1
  obtain ⟨k,hk⟩ := hzb.2 _ (both hz).2
  have ex : (w.step l).inc (b i) = x := (w.stage (l+1)).code.injective
    (((w.step l).code _).trans hi)
  have ey : (w.step l).inc (b k) = y := (w.stage (l+1)).code.injective
    (((w.step l).code _).trans hk)
  exact (w.step l).closed (b i) (b k) (by rw [ex,ey]; exact h)

variable {n : V → V4} (e : w.body ≃ₜ wallRegion n)

theorem raw_escape (C : Set H) (hc : IsCompact C) : ∀ᶠ m in atTop,
    ∀ x y, (w.labeling q).atRim (m+1) x y →
      ∀ z ∈ w.edgeSet q x y, (e z).val ∉ C := by
  have h := (wall_closed n).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  filter_upwards [compact_eventually w.series (e.isCompact_preimage.mpr h)] with m hm
  exact fun _ _ hr _ hz he => Set.disjoint_left.mp (outside hr) hz (interior_subset (hm he))

end CFMPA.Quant.Physical.Tower

