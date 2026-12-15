import Lean_Code.Proofs.Sharp.Develop
import Mathlib.Topology.Homotopy.Lifting

/-! Continuation of charts over the hyperbolic model. Germs are
represented by radius-r charts, with values outside their ball fixed
canonically. Rigidity on overlaps makes these representatives unique. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric
open scoped Classical

variable {Z : Type} [MetricSpace Z] {r : ℝ}

structure Rules (Z : Type) [MetricSpace Z] (r : ℝ) : Prop where
  pos : 0 < r
  extend : ∀ (y : Model) (g : Model → Z) (z : Model), Good r y g → dist z y < r/4 →
    ∃ h, Good r z h ∧ EqOn g h (ball y r ∩ ball z r)
  uniq : ∀ (y z : Model) (g h : Model → Z), Good r y g → Good r z h →
    (∃ w, w ∈ ball y r ∩ ball z r ∧ g =ᶠ[𝓝 w] h) → EqOn g h (ball y r ∩ ball z r)

structure Chart (Z : Type) [MetricSpace Z] (r : ℝ) where
  x : Model
  g : Model → Z
  good : Good r x g
  norm : ∀ y, y ∉ ball x r → g y = g x

namespace Chart

theorem make (hr : 0 < r) (x : Model) (f : Model → Z) (hf : Good r x f) :
    ∃ a : Chart Z r, a.x = x ∧ EqOn f a.g (ball x r) := by
  let g := fun y => if y ∈ ball x r then f y else f x
  have he : EqOn f g (ball x r) := fun _ h => (if_pos h).symm
  have hx := he (mem_ball_self hr)
  have hg : Good r x g := by
    refine ⟨?_,fun u hu v hv => by rw [← he hu,← he hv];exact hf.2 u hu v hv⟩
    rw [← hx]
    exact hf.1.congr he
  exact ⟨⟨x,g,hg,fun y hy => (if_neg hy).trans hx⟩,rfl,he⟩

def sheet (a : Chart Z r) : Set (Chart Z r) :=
  {b | b.x ∈ ball a.x (r/4) ∧ EqOn a.g b.g (ball a.x r ∩ ball b.x r)}

instance : TopologicalSpace (Chart Z r) where
  IsOpen U := ∀ a ∈ U, ∀ᶠ y in 𝓝 a.x, ∀ b : Chart Z r, b.x = y → b ∈ a.sheet → b ∈ U
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ _ _ _ => trivial
  isOpen_inter := fun _ _ h k a ha => ((h a ha.1).and (k a ha.2)).mono
    fun _ e b hb h' => ⟨e.1 b hb h',e.2 b hb h'⟩
  isOpen_sUnion := by
    rintro U hu a ⟨u,hm,ha⟩
    exact (hu u hm a ha).mono fun _ e b hb h' => ⟨u,hm,e b hb h'⟩

theorem proj_cont : Continuous (x : Chart Z r → Model) := by
  refine continuous_def.mpr fun U h a ha => ?_
  exact (h.eventually_mem ha).mono fun y hy b hb _ => show b.x ∈ U by rwa [hb]

theorem symm {a b : Chart Z r} (h : b ∈ a.sheet) : a ∈ b.sheet :=
  ⟨by rw [mem_ball,dist_comm]; exact h.1,fun _ hy => (h.2 ⟨hy.2,hy.1⟩).symm⟩

variable (R : Rules Z r)

include R in
theorem self (a : Chart Z r) : a ∈ a.sheet := ⟨mem_ball_self (by linarith [R.pos]),fun _ _ => rfl⟩

include R in
theorem join {a b c : Chart Z r} (h : b ∈ a.sheet) (k : c ∈ b.sheet)
    (hc : c.x ∈ ball a.x (r/4)) : c ∈ a.sheet := by
  have hb : b.x ∈ ball a.x r := ball_subset_ball (by linarith [R.pos] : r/4 ≤ r) h.1
  have hd : b.x ∈ ball c.x r := ball_subset_ball (by linarith [R.pos] : r/4 ≤ r) (symm k).1
  have he : b.x ∈ ball b.x r := mem_ball_self R.pos
  refine ⟨hc,R.uniq _ _ _ _ a.good c.good ⟨b.x,⟨hb,hd⟩,?_⟩⟩
  filter_upwards [isOpen_ball.mem_nhds hb,isOpen_ball.mem_nhds he,isOpen_ball.mem_nhds hd]
    with y hy hy' hy''
  exact (h.2 ⟨hy,hy'⟩).trans (k.2 ⟨hy',hy''⟩)

include R in
theorem open_sheet (a : Chart Z r) : IsOpen a.sheet := by
  intro b hb
  exact (isOpen_ball.eventually_mem hb.1).mono fun y hy c hc hk =>
    join R hb hk (hc.symm ▸ hy)

include R in
theorem inj (a : Chart Z r) : InjOn x a.sheet := by
  intro b hb c hc eq
  have h := join R (symm hb) hc (show c.x ∈ ball b.x (r/4) by rw [eq]; exact (self R c).1)
  have he : b.g = c.g := by
    have hu : b.x ∈ ball c.x r := by rw [eq]; exact mem_ball_self R.pos
    ext z
    by_cases hz : z ∈ ball b.x r
    · exact h.2 ⟨hz,by rwa [← eq]⟩
    rw [b.norm _ hz,c.norm _ (by rwa [← eq]),← eq]
    exact h.2 ⟨mem_ball_self R.pos,hu⟩
  cases b; cases c
  simp only at he eq
  subst_vars
  rfl

include R in
theorem surj (a : Chart Z r) : SurjOn x a.sheet (ball a.x (r/4)) := by
  intro z hz
  obtain ⟨f,hf,he⟩ := R.extend _ _ z a.good hz
  obtain ⟨b,hb,hg⟩ := make R.pos _ f hf
  refine ⟨b,⟨by rwa [hb],?_⟩,hb⟩
  rw [hb]
  exact fun _ h => (he h).trans (hg h.2)

include R in
theorem sheet_top (a : Chart Z r) {U : Set Model} (hu : U ⊆ ball a.x (r/4)) :
    IsOpen U ↔ IsOpen (x ⁻¹' U ∩ a.sheet) := by
  refine ⟨fun h => (h.preimage proj_cont).inter (open_sheet R a),fun h => ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨b,hb,rfl⟩ := surj R a (hu hy)
  filter_upwards [h b ⟨hy,hb⟩,isOpen_ball.mem_nhds (mem_ball_self
    (by linarith [R.pos] : 0 < r/4) (x := b.x))] with z hz hz'
  obtain ⟨c,hc,rfl⟩ := surj R b hz'
  exact (hz c rfl hc).1

include R in
theorem onto [PreconnectedSpace Model] (a : Chart Z r) : Function.Surjective (x : Chart Z r → Model) := by
  let T := range (x : Chart Z r → Model)
  have hopen : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨b,rfl⟩
    exact mem_of_superset (ball_mem_nhds _ (by linarith [R.pos] : 0 < r/4))
      (fun z hz => by obtain ⟨c,_,he⟩ := surj R b hz; exact ⟨c,he⟩)
  have hclosed : IsClosed T := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [ball_mem_nhds y (by linarith [R.pos] : 0 < r/4)] with z hz
    rintro ⟨b,rfl⟩
    obtain ⟨c,_,he⟩ := surj R b (show y ∈ ball b.x (r/4) by rw [mem_ball,dist_comm]; exact hz)
    exact hy ⟨c,he⟩
  exact range_eq_univ.mp ((show IsClopen T from ⟨hclosed,hopen⟩).eq_univ ⟨a.x,a,rfl⟩)

include R in
theorem cover [PreconnectedSpace Model] (a : Chart Z r) : IsCoveringMap (x : Chart Z r → Model) := by
  intro b
  let F := {t : Chart Z r // t.x = b}
  let U (i : F) := i.val.sheet
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  obtain ⟨w,hw⟩ := onto R a b
  letI : Nonempty F := ⟨⟨w,hw⟩⟩
  letI : Nonempty (Model → Chart Z r) := ⟨fun _ => a⟩
  have he (i : F) {W : Set Model} (h : W ⊆ ball b (r/4)) :
      IsOpen W ↔ IsOpen (x ⁻¹' W ∩ U i) :=
    sheet_top R i.val (by rw [i.property]; exact h)
  have hi (i : F) : InjOn x (U i) := inj R _
  have hs (i : F) : SurjOn x (U i) (ball b (r/4)) := by
    rw [← i.property]
    exact surj R _
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j h
    refine disjoint_left.mpr fun t ht ht' => h (Subtype.ext ?_)
    exact inj R t (symm ht) (symm ht') (i.property.trans j.property.symm)
  have hu : (x : Chart Z r → Model) ⁻¹' ball b (r/4) ⊆ ⋃ i, U i := by
    intro t ht
    obtain ⟨k,hk,hb⟩ := surj R t (show b ∈ ball t.x (r/4) by rw [mem_ball,dist_comm];exact ht)
    exact mem_iUnion.mpr ⟨⟨k,hb⟩,symm hk⟩
  let tr := IsOpen.trivializationDiscrete U (ball b (r/4)) isOpen_ball he hi hs hd hu
  exact (IsEvenlyCovered.of_trivialization (t := tr)
    (show b ∈ ball b (r/4) from mem_ball_self (by linarith [R.pos]))).to_isEvenlyCovered_preimage

include R in
theorem section_map (a : Chart Z r) :
    ∃ f : ↥(ball a.x (r/4)) → Chart Z r, Continuous f ∧
      (∀ y, f y ∈ a.sheet ∧ (f y).x = y.val) ∧ f ⟨a.x,(self R a).1⟩ = a := by
  choose f hf he using fun y : ↥(ball a.x (r/4)) => surj R a y.property
  refine ⟨f,?_,fun y => ⟨hf y,he y⟩,inj R a (hf _) (self R a) (he _)⟩
  apply continuous_def.mpr
  intro W hW
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hh := hW (f y) hy
  rw [he] at hh
  have ht := continuous_subtype_val.tendsto y
  filter_upwards [ht.eventually hh,ht.eventually (ball_mem_nhds y.val
    (by linarith [R.pos] : 0 < r/4))] with z hz hz'
  exact hz _ (he z) (join R (symm (hf y)) (hf z) (by rwa [he,he]))

end Chart
end CFMPA.Development
