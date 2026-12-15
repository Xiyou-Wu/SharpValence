import Lean_Code.Proofs.Descent.UniqueMarking
import Lean_Code.Proofs.Descent.Boundary
import Lean_Code.Proofs.ChartTarget

/-! R2 §§7,12. Compare two arbitrary intrinsic metrics via the common
straightened realization. The isometry represents the prescribed
homeomorphism through maps of pairs and is unique even among isometries
related by ordinary homotopies. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Spec CFMP7.Kernel CFMP7.Realization Set
open scoped unitInterval
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

private theorem compare {Z : Type} [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {D : Set Z} (f : X ≃ₜ Y) (map : MapsTo f A B)
    (a : Z ≃ₜ X) (u : Z ≃ₜ X) (v : Z ≃ₜ Y)
    (dist_eq : ∀ i j, dist (u i) (u j) = dist (v i) (v j))
    (hu : MapsTo u.symm A D)
    (H : (⟨a,a.continuous⟩ : C(Z,X)).HomotopyWith ⟨u,u.continuous⟩ (fun g => MapsTo g D A))
    (G : (⟨a.trans f,(a.trans f).continuous⟩ : C(Z,Y)).HomotopyWith
      ⟨v,v.continuous⟩ (fun g => MapsTo g D B)) :
    ∃ E : X ≃ᵢ Y, ContinuousMap.HomotopicWith (⟨f,f.continuous⟩ : C(X,Y))
      ⟨E,E.continuous⟩ (fun g => MapsTo g A B) := by
  let E : X ≃ᵢ Y := ⟨(u.symm.trans v).toEquiv,isometry_iff_dist_eq.mpr (fun x y => by
    change dist (v (u.symm x)) (v (u.symm y)) = _
    rw [← dist_eq,u.apply_symm_apply,u.apply_symm_apply])⟩
  let b := u.symm.trans (a.trans f)
  have hc : Continuous (fun z : I × X => (z.1,u.symm z.2)) :=
    continuous_fst.prodMk (u.symm.continuous.comp continuous_snd)
  let H' : (⟨b,b.continuous⟩ : C(X,Y)).HomotopyWith ⟨f,f.continuous⟩ (fun g => MapsTo g A B) :=
    ⟨⟨⟨fun z => f (H (z.1,u.symm z.2)),f.continuous.comp (H.continuous.comp hc)⟩,
      fun x => congrArg f (H.map_zero_left _),
      fun x => congrArg f ((H.map_one_left _).trans (u.apply_symm_apply x))⟩,
      fun t _ hx => map (H.prop t (hu hx))⟩
  let G' : (⟨b,b.continuous⟩ : C(X,Y)).HomotopyWith ⟨E,E.continuous⟩ (fun g => MapsTo g A B) :=
    ⟨⟨⟨fun z => G (z.1,u.symm z.2),G.continuous.comp hc⟩,
      fun x => G.map_zero_left _,fun x => G.map_one_left _⟩,
      fun t _ hx => G.prop t (hu hx)⟩
  exact ⟨E,⟨H'.symm.trans G'⟩⟩

theorem marked_rigidity [ConnectedSpace X] {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)
    (s : Seven P) (a : FixedCore P ≃ₜ X) (ix : Intrinsic X) (iy : Intrinsic Y)
    (cx : ∀ x, LocalChart (a '' boundary (standard_compatible P)) x)
    {B : Set Y} (cy : ∀ y, LocalChart B y) (f : X ≃ₜ Y) :
    ∃ E : X ≃ᵢ Y, ContinuousMap.HomotopicWith (⟨f,f.continuous⟩ : C(X,Y))
      ⟨E,E.continuous⟩ (fun g => MapsTo g (a '' boundary (standard_compatible P)) B) ∧
      ∀ F : X ≃ᵢ Y, ContinuousMap.Homotopic (⟨f,f.continuous⟩ : C(X,Y))
        ⟨F,F.continuous⟩ → F = E := by
  have eq (x) := Sharp.boundary_homeomorph f (fun _ => Sharp.from_local_chart (cx _))
    (fun _ => Sharp.from_local_chart (cy _)) x
  have hb : (a.trans f) '' boundary (standard_compatible P) = B := by
    change (f ∘ a) '' _ = _
    rw [Set.image_comp]
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [f.injective.mem_set_image,eq]
  letI := glued_compact (standard_compatible P)
  letI := a.compactSpace
  letI : ConnectedSpace Y := by
    rw [connectedSpace_iff_univ,← f.surjective.range_eq]
    exact isConnected_range f.continuous
  have conn := chart_connected P a
  have o := chart_noReturn P a cx
  obtain ⟨W,n,p,hn,hp,onto,met,_⟩ := chart_develop P a cx
  obtain ⟨U,m,q,hm,hq,sur,met',_⟩ := chart_develop P (a.trans f) (by rwa [hb])
  let M := from_chart_data P a ix hn hp onto met
  let N := from_chart_data P (a.trans f) iy hm hq sur met'
  letI := M.metric
  letI := N.metric
  obtain ⟨L,_,_,k,d,_,_,_,_,all⟩ := turn_marking P conn o s
  obtain ⟨u,du,⟨H⟩,im⟩ := all M
  obtain ⟨v,dv,⟨G⟩,_⟩ := all N
  let c := gramOf_compatible (edgeMap P) _ k.pos
  have hu : MapsTo u.symm M.rim (boundary c) := by
    intro x hx
    apply (M.exact_rim conn o s u _ im (u.symm x)).mp
    rwa [u.apply_symm_apply]
  obtain ⟨E,hE⟩ := compare (B := B) f (fun x hx => (eq x).mpr hx)
    ((fixedCoreHomeomorph c).trans a) u v (fun i j => (du i j).trans (dv i j).symm)
    hu H (by rw [← hb]; exact G)
  refine ⟨E,hE,fun F hF => unique_isometry (rim_nonempty P a) cx F E ?_⟩
  exact hF.symm.trans ⟨hE.some.toHomotopy⟩

end CFMPA.Descent.Marking
