import Lean_Code.Foundations.Winding.Frontier
import Lean_Code.Foundations.Winding.PeelGraph

/-! R2. Combinatorial Euler bound for any proper connected subcomplex,
obtained by peeling it back to a graph. -/
namespace CFMP7.Winding.Radii
open Finset Ball
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z : V}
  {F : Finset (Tri V)} {S : Finset V} {E : Finset (V × V)}

def carries (F : Finset (Tri V)) (E : Finset (V × V)) :=
  ∀ x y, arcIn F x y → (x,y) ∈ E

theorem peel_bound (hr : RegularRim D) (hc : FanConnected D) (hl : LinkedRim D)
    (hs : S.Nonempty) (hf : F ⊆ surface D) (ho : ∃ t ∈ surface D, t ∉ F)
    (he : GraphOn S E) (hw : carries F E) :
    2*S.card + 2*F.card ≤ E.card + 2 := by
  induction F using Finset.strongInductionOn generalizing E with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · simpa [h] using he.card hs
    obtain ⟨x,y,⟨z,t,ht,htw⟩,hno⟩ := exposed_exists hf hr hc hl h ho
    have hz : Wedge F x y z := ⟨_,ht,htw⟩
    have hu := wedge_on hf hz
    obtain ⟨h1,h2,h3,_⟩ := hu.1.1
    have hxy := hw x y ⟨_,hz⟩
    have eq := lose_card hxy (he.swap _ _ hxy) h1
    have he' := he.lose (he.swap _ _ (hw _ _ ⟨_,hz.rotate.rotate⟩))
      (he.swap _ _ (hw _ _ ⟨_,hz.rotate⟩)) h2 h3
    have hw' : carries (F.erase t) (lose E x y) := by
      rintro a b ⟨c,u,hu',huw⟩
      obtain ⟨hne,hm⟩ := mem_erase.mp hu'
      have ha : arcIn F a b := ⟨_,_,hm,huw⟩
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hw _ _ ha⟩⟩
      · intro hh
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
        exact hno ha
      intro hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      have hh' := hr _ _ _ _ hu (wedge_on hf ⟨_,hm,huw⟩)
      subst c
      exact hne (surface_unique (hf hm) (hf ht) huw htw)
    have hsub := erase_subset t F
    obtain ⟨o,ho,hno⟩ := ho
    have hle := ih _ (erase_ssubset ht) (Subset.trans hsub hf)
      ⟨_,ho,fun h => hno (hsub h)⟩ he' hw'
    have hcard := card_erase_add_one ht
    omega

end
end CFMP7.Winding.Radii
