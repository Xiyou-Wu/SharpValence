import Lean_Code.Proofs.Family.ObserverLoop
import Lean_Code.Proofs.Local.Equivariance
import Lean_Code.Foundations.Winding.SectorCone

/-! R2 §4. An explicit punctured-plane homotopy between any two
completed curves with equal real variation. The two observers, depths,
and detour choices may all differ. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open Set Filter Topology
open scoped unitInterval Classical

private theorem fixed_lift {z w : ℂ} {γ : Path z w} (hn : ∀ i, γ i ≠ 0) :
    ∃ f : I → ℝ, Continuous f ∧ f 0 = z.arg ∧ f 1 = variation γ + z.arg ∧
      ∀ i, (f i : Angle) = ((γ i).arg : Angle) := by
  obtain ⟨f,hf,he⟩ := path_lift γ.continuous hn
  refine ⟨fun i => f i - f 0 + z.arg,(hf.sub continuous_const).add continuous_const,
    by simp,by rw [variation_eq_of_lift hf he],?_⟩
  intro i
  rw [Angle.coe_add,Angle.coe_sub,he,he,Path.source,sub_add_cancel]

private theorem polar (z : ℂ) : (‖z‖ : ℂ) * unitRay (z.arg : Angle) = z := by
  apply Complex.ext <;> simp [unitRay,Angle.sin_coe,Angle.cos_coe]

theorem punctured {z w : ℂ} {γ η : Path z w} (hγ : ∀ i, γ i ≠ 0) (hη : ∀ i, η i ≠ 0)
    (eq : variation γ = variation η) :
    ∃ F : I × I → ℂ, Continuous F ∧ (∀ i, F i ≠ 0) ∧ (∀ i, F (0,i) = γ i) ∧
       (∀ i, F (1,i) = η i) ∧ (∀ s, F (s,0) = z) ∧ (∀ s, F (s,1) = w) := by
  obtain ⟨f,hf,f0,f1,fe⟩ := fixed_lift hγ
  obtain ⟨g,hg,g0,g1,ge⟩ := fixed_lift hη
  let r (i : I × I) := (1-i.1.val)*‖γ i.2‖ + i.1.val*‖η i.2‖
  let θ (i : I × I) := (1-i.1.val)*f i.2 + i.1.val*g i.2
  let F (i : I × I) := (r i : ℂ) * unitRay (θ i : Angle)
  have hc : Continuous (fun x : ℝ => unitRay (x : Angle)) := by
    have e : (fun x : ℝ => unitRay (x : Angle)) =
        fun x : ℝ => (Real.cos x : ℂ) + (Real.sin x : ℂ)*Complex.I := by
      funext x; apply Complex.ext <;> simp [unitRay,Angle.sin_coe,Angle.cos_coe,-Complex.ofReal_cos,-Complex.ofReal_sin]
    rw [e]; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have ht : Continuous θ := by unfold θ; fun_prop
  refine ⟨F,(Complex.continuous_ofReal.comp hr).mul (hc.comp ht),?_,?_,?_,?_,?_⟩
  · intro i
    have hp : 0 < r i := by
      unfold r
      rcases i.1.property.1.eq_or_lt with h|h
      · rw [← h,zero_mul,add_zero,sub_zero,one_mul]; exact norm_pos_iff.mpr (hγ _)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr i.1.property.2) (norm_nonneg _))
        (mul_pos h (norm_pos_iff.mpr (hη _)))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (unitRay_ne _)
  · intro i; simp [F,θ,r,fe,polar]
  · intro i; simp [F,θ,r,ge,polar]
  · intro s
    have h : θ (s,0) = z.arg := by simp [θ,f0,g0]; ring
    have k : r (s,0) = ‖z‖ := by simp [r]; ring
    exact show F (s,0) = z by unfold F; rw [h,k,polar]
  · intro s
    have h : θ (s,1) = f 1 := by simp [θ,f1,g1,eq]; ring
    have k : r (s,1) = ‖w‖ := by simp [r]; ring
    exact show F (s,1) = w by unfold F; rw [h,k,fe,Path.target,polar]

variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

theorem inside_coordinates (g : Tiled t a b) (p : Poles n a b) (x : H)
    (hx : x ∈ interior (wallRegion n)) :
    ∃ o : H, o.val = p.M.mulVec x.val ∧ p.Inside o := by
  obtain ⟨j,_⟩ := g.ne
  have unit := (p.iso _ _).trans x.property.1
  have h (i) : lorentz (p.M.mulVec x.val) (p.vec i) < 0 := by
    refine (p.iso _ _).trans_lt ((interior_subset hx i).lt_of_ne ?_)
    exact fun e => wall_not_int (g.hn.1 i) e hx
  exact ⟨⟨_,unit,CFMPA.Kojima.time_positive (p.aligned_hn g.hn) (p.aligned_tile (t j))
    unit (fun i => (h i).le)⟩,rfl,h⟩

theorem observer_homotopy (g : Tiled t a b) (p : Poles n a b) (f : FaceAt t a b c d d)
    {o o' : H} (ho : p.Inside o) (ho' : p.Inside o') (D : ℕ → Set J)
    (seen : ∀ j, ∀ᶠ l in atTop, j ∈ D l) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ k ≥ N, ∀ γ η : Path (p.z c) (p.z d),
      p.Viewed t (p.outer t g.hn (D l)) o c d γ →
      p.Viewed t (p.outer t g.hn (D k)) o' c d η →
      variation γ = variation η ∧ variation γ = (p.z d / p.z c).arg ∧
      ∃ F : I × I → ℂ, Continuous F ∧ (∀ i, F i ≠ 0) ∧ (∀ i, F (0,i) = γ i) ∧
        (∀ i, F (1,i) = η i) ∧ (∀ s, F (s,0) = p.z c) ∧ (∀ s, F (s,1) = p.z d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((p.clear_outer g ho D seen).and (p.clear_outer g ho' D seen))
  refine ⟨N,?_⟩
  intro l hl k hk γ η hγ hη
  obtain ⟨h₁,e₁,_⟩ := p.complete_viewed g ho (hN l hl).1 f hγ
  obtain ⟨h₂,e₂,_⟩ := p.complete_viewed g ho' (hN k hk).2 f hη
  have eq := e₁.trans e₂.symm
  exact ⟨eq,e₁,punctured h₁ h₂ eq⟩

end CFMPA.Quant.Axis.Poles
#print axioms CFMPA.Quant.Axis.Poles.observer_homotopy
