import Lean_Code.Proofs.Global.ExtendIso
import Lean_Code.Proofs.Sharp.Develop

/-! R2 §3. Uniqueness and continuation of model charts in a uniform
atlas. The two continuations are compared inside one larger chart. -/
noncomputable section
namespace CFMPA.Development
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

theorem extend_model (S : Set Model) (hi : (interior S).Nonempty) (φ : Model → Model)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (φ x) (φ y) = dist x y) :
    ∃! g : Model ≃ᵢ Model, EqOn g φ S := by
  let A := identifyH ⁻¹' S
  have ha : (interior A).Nonempty := by
    obtain ⟨x,hx⟩ := hi
    exact ⟨x.pt,mem_interior_iff_mem_nhds.mpr
      (identifyH_continuous.continuousAt (mem_interior_iff_mem_nhds.mp hx))⟩
  let ψ := identifyH.symm ∘ φ ∘ identifyH
  obtain ⟨g,⟨hg,eg⟩,hu⟩ := extend_iso A ha ψ (fun x hx y hy => h _ hx _ hy)
  let e := (identifyH.symm.trans g).trans identifyH
  have he : Isometry e := Isometry.of_dist_eq (fun x y => hg _ _)
  refine ⟨⟨e,he⟩,fun x hx => congrArg identifyH (eg (show x.pt ∈ A from hx)),?_⟩
  intro f hf
  let k := (identifyH.trans f.toEquiv).trans identifyH.symm
  have hk : k = g := hu k ⟨fun x y => f.dist_eq _ _,
    fun x hx => congrArg identifyH.symm (hf (show identifyH x ∈ S from hx))⟩
  exact IsometryEquiv.ext (fun x => congrArg identifyH (DFunLike.congr_fun hk x.pt))

variable {Z : Type} [MetricSpace Z] {r : ℝ} (hr : 0 < r)

include hr in
theorem Good.factor {x y : Model} {g f : Model → Z} (hg : Good r y g)
    (hf : Good (4*r) x f) (w : Model) (hw : w ∈ ball y r) (he : f x = g w) :
    ∃ k : Model ≃ᵢ Model, MapsTo k (ball y r) (ball x (4*r)) ∧ EqOn (f ∘ k) g (ball y r) := by
  have h (z : Model) (hz : z ∈ ball y r) : g z ∈ ball (f x) (4*r) := by
    rw [mem_ball,he,hg.2 z hz w hw]
    have ht := dist_triangle z y w
    rw [dist_comm y w] at ht
    rw [mem_ball] at hz hw
    linarith
  letI : Nonempty Model := ⟨x⟩
  let ψ := Function.invFunOn f (ball x (4*r)) ∘ g
  have mem (z : Model) (hz : z ∈ ball y r) : ψ z ∈ ball x (4*r) :=
    hf.1.surjOn.mapsTo_invFunOn (h z hz)
  have eg (z : Model) (hz : z ∈ ball y r) : f (ψ z) = g z :=
    hf.1.invOn_invFunOn.2 (h z hz)
  have hi : (interior (ball y r)).Nonempty :=
    ⟨y,by rw [isOpen_ball.interior_eq];exact mem_ball_self hr⟩
  have hh (z) (hz : z ∈ ball y r) (u) (hu : u ∈ ball y r) :
      dist (ψ z) (ψ u) = dist z u := by
    rw [← hf.2 _ (mem _ hz) _ (mem _ hu),eg _ hz,eg _ hu,hg.2 _ hz _ hu]
  obtain ⟨k,hk,_⟩ := extend_model _ hi ψ hh
  exact ⟨k,fun z hz => (hk hz).symm ▸ mem z hz,fun z hz => by
    rw [Function.comp_apply,hk hz];exact eg z hz⟩

private theorem resize {x z : Model} {f : Model → Z} (hf : Good (4*r) x f)
    (k : Model ≃ᵢ Model) (hz : dist (k z) x < r) : Good r z (f ∘ k) := by
  have hr : 0 < r := dist_nonneg.trans_lt hz
  have hz' : k z ∈ ball x (4*r) := mem_ball.mpr (by linarith)
  have hk {u} (hu : u ∈ ball z r) : k u ∈ ball x (4*r) := by
    have H := dist_triangle (k u) (k z) x
    rw [k.dist_eq] at H
    rw [mem_ball] at hu ⊢
    linarith
  have h (u) (hu : u ∈ ball z r) (v) (hv : v ∈ ball z r) :
      dist ((f ∘ k) u) ((f ∘ k) v) = dist u v := by
    rw [Function.comp_apply,Function.comp_apply,hf.2 _ (hk hu) _ (hk hv),k.dist_eq]
  refine ⟨⟨fun u hu => mem_ball.mpr ((h u hu z (mem_ball_self hr)).trans_lt hu),
    fun u hu v hv e => dist_eq_zero.mp (by rw [← h u hu v hv,e,dist_self]),?_⟩,h⟩
  intro w hw
  change dist w (f (k z)) < r at hw
  have hw' : w ∈ ball (f x) (4*r) := by
    have ht := dist_triangle w (f (k z)) (f x)
    rw [hf.2 _ hz' _ (mem_ball_self (by linarith))] at ht
    rw [mem_ball];linarith
  obtain ⟨v,hv,rfl⟩ := hf.1.surjOn hw'
  rw [hf.2 _ hv _ hz'] at hw
  refine ⟨k.symm v,?_,by simp⟩
  rw [mem_ball,← k.dist_eq (k.symm v),k.apply_symm_apply]
  exact hw

variable (atlas : ∀ t : Z, ∃ u : Model, ∃ g : Model → Z, Good (4*r) u g ∧ g u = t)
include hr atlas

theorem good_ext (y : Model) (g : Model → Z) (z : Model) (hg : Good r y g)
    (hz : dist z y < r/4) : ∃ h, Good r z h ∧ EqOn g h (ball y r ∩ ball z r) := by
  obtain ⟨x,f,hf,he⟩ := atlas (g y)
  have hy : y ∈ ball y r := mem_ball_self hr
  obtain ⟨k,hk,e⟩ := hg.factor hr hf y hy he
  have ek : k y = x := hf.1.injOn (hk hy) (mem_ball_self (by linarith)) ((e hy).trans he.symm)
  exact ⟨_,resize hf k (z:=z) (by rw [← ek,k.dist_eq];linarith),e.symm.mono inter_subset_left⟩

theorem good_uniq (y z : Model) (g h : Model → Z) (hg : Good r y g) (hh : Good r z h)
    (hw : ∃ w, w ∈ ball y r ∩ ball z r ∧ g =ᶠ[𝓝 w] h) :
    EqOn g h (ball y r ∩ ball z r) := by
  obtain ⟨w,⟨hy,hz⟩,e⟩ := hw
  obtain ⟨x,f,hf,he⟩ := atlas (g w)
  obtain ⟨u,hu,eu⟩ := hg.factor hr hf w hy he
  obtain ⟨v,hv,ev⟩ := hh.factor hr hf w hz (he.trans e.eq_of_nhds)
  let S := (ball y r ∩ ball z r) ∩ {a | g a = h a}
  have hi : (interior S).Nonempty := ⟨w,mem_interior_iff_mem_nhds.mpr
    (inter_mem (inter_mem (isOpen_ball.mem_nhds hy) (isOpen_ball.mem_nhds hz)) e)⟩
  have eq : u = v := (extend_model S hi v (fun _ _ _ _ => v.dist_eq _ _)).unique
    (fun a ha => hf.1.injOn (hu ha.1.1) (hv ha.1.2)
      ((eu ha.1.1).trans (ha.2.trans (ev ha.1.2).symm))) (fun _ _ => rfl)
  subst v
  exact fun a ha => (eu ha.1).symm.trans (ev ha.2)

end CFMPA.Development
