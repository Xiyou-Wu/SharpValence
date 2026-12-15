import Lean_Code.Proofs.Cover.Coordinates

/-! R2 §3 lines 378–385. Each level gives finitely many compact charts.
The charts have the final topology because the next level contains
each point of the current level in its relative interior. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Realization CFMP7.Spec
open Set Function Truncated Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) {src : Stage A} (s : Series A)

abbrev Tile (s : Series A) := Σ n : ℕ, (s.stage n).Cell

def code (c : src.Cell) : Code :=
  ⟨src.code ∘ vert r c,src.code.injective.comp (vert_inj r c)⟩

theorem code_range (c : src.Cell) : range (code r c) = support src c.val := by
  change range (src.code ∘ vert r c) = range (src.code ∘ c.val)
  rw [range_comp,vert_range,range_comp]

def chart (b : Tile s) (x : Model) : ↥(K s) :=
  ⟨extend (code r b.2) x,mem_iUnion.mpr ⟨b.1,b.2.val,b.2.property,by
    rw [← code_range]
    exact extend_mem _ _⟩⟩

theorem chart_cont (b : Tile s) : Continuous (chart r s b) :=
  (extend_cont _).subtype_mk _

theorem chart_layer (n : ℕ) {w : ↥(K s)} :
    w ∈ layer s n ↔ ∃ (c : (s.stage n).Cell) (x : Model), chart r s ⟨n,c⟩ x = w := by
  constructor
  · rintro ⟨b,hb,hw⟩
    let c : (s.stage n).Cell := ⟨b,hb⟩
    obtain ⟨x,hx⟩ := recover (code r c) (by rw [code_range];exact hw)
    exact ⟨c,x,Subtype.ext hx⟩
  · rintro ⟨c,x,rfl⟩
    exact ⟨c.val,c.property,by rw [← code_range];exact extend_mem _ _⟩

theorem chart_surj (w : ↥(K s)) : ∃ b y, chart r s b y = w := by
  obtain ⟨n,hn⟩ := fills s w
  obtain ⟨c,x,he⟩ := (chart_layer r s n).mp hn
  exact ⟨⟨n,c⟩,x,he⟩

theorem chart_open (W : Set ↥(K s)) : IsOpen W ↔ ∀ b, IsOpen (chart r s b ⁻¹' W) := by
  refine ⟨fun h b => h.preimage (chart_cont r s b),fun h => ?_⟩
  have H (n : ℕ) : IsClosed (layer s n \ W) := by
    have e : layer s n \ W = ⋃ c : (s.stage n).Cell,
        chart r s ⟨n,c⟩ '' (chart r s ⟨n,c⟩ ⁻¹' W)ᶜ := by
      ext w
      constructor
      · rintro ⟨hw,hn⟩
        obtain ⟨c,x,rfl⟩ := (chart_layer r s n).mp hw
        exact mem_iUnion.mpr ⟨c,x,hn,rfl⟩
      · intro hw
        obtain ⟨c,x,hx,rfl⟩ := mem_iUnion.mp hw
        exact ⟨(chart_layer r s n).mpr ⟨c,x,rfl⟩,hx⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun c =>
      ((h _).isClosed_compl.isCompact.image (chart_cont r s ⟨n,c⟩)).isClosed
  refine isOpen_iff_forall_mem_open.mpr fun w hw => ?_
  obtain ⟨n,hn⟩ := fills s w
  exact ⟨interior (layer s (n+1)) ∩ (layer s (n+1) \ W)ᶜ,fun x hx => by_contra fun he => hx.2 ⟨interior_subset hx.1,he⟩,
    isOpen_interior.inter (H (n+1)).isOpen_compl,interior_step s n hn,fun hh => hh.2 hw⟩

def label (b : Tile s) : T := (tet b.2).1

theorem chart_mate (b : Tile s) (i : Idx) :
    ∃ c, label s c = P.mate (label s b) i ∧
      ∀ x : Model, x.val i = 0 →
        chart r s c (moved (P.label (label s b) i) x) = chart r s b x := by
  obtain ⟨d,_,he,hv⟩ := mate_exists r (s.next b.1).toLink b.2 i
  refine ⟨⟨b.1+1,d⟩,congrArg Prod.fst he,fun x hx => Subtype.ext ?_⟩
  exact extend_moved (P.label (label s b) i) i (fun j ne =>
    ((s.next b.1).toLink.code _).symm.trans (congrArg (s.stage (b.1+1)).code (hv j ne))) x hx

theorem later {n m : ℕ} (h : n ≤ m) (b : (s.stage n).Cell) :
    ∃ c : (s.stage m).Cell, tet c = tet b ∧ code r c = code r b := by
  induction h with
  | refl => exact ⟨b,rfl,rfl⟩
  | @step k _ ih =>
    obtain ⟨c,he,hc⟩ := ih
    let g := (s.next k).toLink
    refine ⟨g.lift c,(tet_lift g c).trans he,Eq.trans ?_ hc⟩
    ext i
    change (s.stage (k+1)).code (vert r (g.lift c) i) = _
    rw [vert_lift,g.code]
    rfl

end CFMPA.Cover.Charts
