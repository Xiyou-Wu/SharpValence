import Lean_Code.Proofs.Quant.Axis
import Mathlib.Topology.Path

/-! Pathwise real variations on the punctured axis plane. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Winding Real
open scoped unitInterval
variable {x y z w : ℂ}

def Triangle (x y z : ℂ) : Prop :=
  ∀ r s q : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ q → 0 < r+s+q →
  (r:ℂ)*x+(s:ℂ)*y+(q:ℂ)*z ≠ 0

def Sector (x y w : ℂ) : Prop :=
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 < r+s ∧ w=(r:ℂ)*x+(s:ℂ)*y

theorem slit (hx : x ≠ 0) (hn : ∀ r : ℝ, 0 ≤ r → (r:ℂ)*x+w ≠ 0) :
    w/x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have hw : w / x = ((w/x).re : ℂ) := Complex.ext rfl (by simpa using h.2)
  have he := (div_eq_iff hx).mp hw
  apply hn (-(w/x).re) (by linarith [h.1])
  rw [Complex.ofReal_neg,neg_mul,← he,neg_add_cancel]

theorem variation_slit {γ : I → ℂ} (hx : x ≠ 0) (hc : Continuous γ)
    (hs : ∀ t, γ t/x ∈ Complex.slitPlane) :
    variation γ = (γ 1/x).arg - (γ 0/x).arg := by
  have hne (t) : γ t ≠ 0 := fun h => Complex.slitPlane_ne_zero (hs t) (by simp [h])
  have hd : Continuous (fun t => (γ t/x).arg) := Complex.continuousOn_arg.comp_continuous (hc.div_const x) hs
  rw [variation_eq_of_lift (hd.add (continuous_const (y := x.arg)))
    (fun t => by rw [Pi.add_apply,Angle.coe_add,Complex.arg_div_coe_angle (hne _) hx,sub_add_cancel])]
  simp

theorem Triangle.left (h : Triangle x y z) : x ≠ 0 := by
  simpa using h 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num)

theorem Triangle.middle (h : Triangle x y z) : y ≠ 0 := by
  simpa using h 0 1 0 le_rfl (by norm_num) le_rfl (by norm_num)

def chord (x y : ℂ) : Path x y where
  toFun t := ((1-(t:ℝ):ℝ):ℂ)*x+((t:ℝ):ℂ)*y
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem chord_sector (x y : ℂ) (t : I) : Sector x y (chord x y t) :=
  ⟨1-t,t,sub_nonneg.mpr t.2.2,t.2.1,by linarith,rfl⟩

theorem Triangle.cocycle (h : Triangle x y z) :
    (y/x).arg + (z/y).arg = (z/x).arg := by
  have hs (t) : chord y z t / x ∈ Complex.slitPlane := by
    obtain ⟨a,b,ha,hb,hc,e⟩ := chord_sector y z t
    rw [e]
    apply slit h.left
    intro r hr
    rw [← add_assoc]
    exact h r a b hr ha hb (by linarith)
  have ht (t) : chord y z t / y ∈ Complex.slitPlane := by
    obtain ⟨a,b,ha,hb,hc,e⟩ := chord_sector y z t
    rw [e]
    apply slit h.middle
    intro r hr
    simpa [add_mul,add_assoc] using h 0 (r+a) b le_rfl (by linarith) hb (by linarith)
  have eq := (variation_slit h.left (chord y z).continuous hs).symm.trans
    (variation_slit h.middle (chord y z).continuous ht)
  simp [div_self h.middle] at eq
  linarith

theorem trans_ne (γ : Path x y) (η : Path y z) (hg : ∀ t, γ t ≠ 0) (he : ∀ t, η t ≠ 0) :
    ∀ t, γ.trans η t ≠ 0 := by
  intro t
  rw [Path.trans_apply]
  split <;> first | apply hg | apply he

theorem variation_trans (γ : Path x y) (η : Path y z) (hg : ∀ t, γ t ≠ 0) (he : ∀ t, η t ≠ 0) :
    variation (γ.trans η) = variation γ + variation η := by
  obtain ⟨u,hu,eu⟩ := path_lift γ.continuous hg
  obtain ⟨v,hv,ev⟩ := path_lift η.continuous he
  let l : Path (u 0) (u 1) := ⟨⟨u,hu⟩,rfl,rfl⟩
  let r : Path (u 1) (v 1-v 0+u 1) :=
    ⟨⟨fun t => v t-v 0+u 1,(hv.sub continuous_const).add continuous_const⟩,by simp,rfl⟩
  have hl (t) : (l.trans r t : Angle) = (((γ.trans η) t).arg : Angle) := by
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact eu _
    · have h (s) : (r s : Angle) = ((η s).arg : Angle) := by
        change ((v s-v 0+u 1 : ℝ) : Angle) = _
        rw [Angle.coe_add,Angle.coe_sub,ev,ev,eu,γ.target,η.source,sub_add_cancel]
      exact h _
  rw [variation_eq_of_lift (l.trans r).continuous hl,variation_eq_of_lift hu eu,
    variation_eq_of_lift hv ev,Path.target,Path.source]
  ring

end CFMPA.Quant.Axis
