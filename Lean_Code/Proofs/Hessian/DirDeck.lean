import Lean_Code.Proofs.Hessian.DirModel

/-! The canonical deck action of an upper half-plane covering. Its
orbits are the full fibers. A radial local distance formula for the
covering suffices to obtain a global action by isometries. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Set Topology Filter

variable {Y : Type} [TopologicalSpace Y]

def deckSubgroup (p : XY → Y) : Subgroup (Equiv.Perm H) where
  carrier := {g | Continuous g ∧ Continuous g.symm ∧ ∀ z, p (g z).val = p z.val}
  one_mem' := ⟨continuous_id,continuous_id,fun _ => rfl⟩
  mul_mem' := by
    rintro g k ⟨hg,hg',he⟩ ⟨hk,hk',hf⟩
    exact ⟨hg.comp hk,hk'.comp hg',fun z => (he (k z)).trans (hf z)⟩
  inv_mem' := by
    rintro g ⟨hg,hg',he⟩
    exact ⟨hg',hg,fun z => by simpa using (he (g.symm z)).symm⟩

abbrev Deck (p : XY → Y) : Type := ↥(deckSubgroup p)

variable (p : XY → Y) (hp : IsCoveringMap (fun x : H => p x.val))

omit [TopologicalSpace Y] in
theorem deck_proj (γ : Deck p) (x : H) : p (γ • x).val = p x.val :=
  γ.property.2.2 x

omit [TopologicalSpace Y] in
theorem deck_continuous (γ : Deck p) : Continuous (fun x : H => γ • x) :=
  γ.property.1

include hp in
theorem deck_group (z w : H) : p z.val = p w.val ↔ ∃ γ : Deck p, γ • z = w := by
  constructor
  · intro h
    obtain ⟨g,cg,pg,eg⟩ := H_lift hp z w h
    obtain ⟨f,cf,pf,ef⟩ := H_lift hp w z h.symm
    letI := H_connected
    have hl : Function.LeftInverse f g := congrFun (hp.eq_of_comp_eq (cf.comp cg) continuous_id
      (funext fun a => (pf (g a)).trans (pg a)) z (by simp [eg,ef]))
    have hr : Function.RightInverse f g := congrFun (hp.eq_of_comp_eq (cg.comp cf) continuous_id
      (funext fun a => (pg (f a)).trans (pf a)) w (by simp [eg,ef]))
    exact ⟨⟨⟨g,f,hl,hr⟩,cg,cf,pg⟩,eg⟩
  rintro ⟨γ,rfl⟩
  exact (deck_proj p γ z).symm

include hp in
theorem deck_free (γ : Deck p) (z : H) (h : γ • z = z) : γ = 1 := by
  letI := H_connected
  apply Subtype.ext
  apply Equiv.ext
  exact congrFun (hp.eq_of_comp_eq (deck_continuous p γ) continuous_id
    (funext (deck_proj p γ)) z h)

omit [TopologicalSpace Y] in
theorem deck_iso (d : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, d (p z.val) (p w.val) = D z w)
    (γ : Deck p) (z w : H) : D (γ • z) (γ • w) = D z w := by
  let g : H ≃ₜ H := ⟨γ.val,γ.property.1,γ.property.2.1⟩
  refine D_global g (fun x => ?_) z w
  filter_upwards [hd x,((deck_continuous p γ).tendsto x).eventually (hd (γ • x))] with y he hf
  change d (p (γ • x).val) (p (γ • y).val) = D (γ • x) (γ • y) at hf
  rw [deck_proj p γ x,deck_proj p γ y] at hf
  exact hf.symm.trans he

include hp in
theorem deck_action [CompactSpace Y] [T2Space Y] (d : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, d (p z.val) (p w.val) = D z w) :
    Action (Deck p) :=
  action_of_cover p hp (deck_group p hp) (deck_iso p d hd) (deck_free p hp)

end CFMPA.Dir
