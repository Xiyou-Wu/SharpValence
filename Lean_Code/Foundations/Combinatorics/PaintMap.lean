import Lean_Code.Foundations.Combinatorics.Paint

/-! Initial labels and the change of ambient vertex set.
    No a priori lifts to a universal cover enter these constructions. -/
noncomputable section
namespace CFMP7.Combinatorics.Paint
open Ball Flags Finset Winding.Relative
open scoped Classical
variable {T V W : Type} {D : Ball.Complex V} {t : Tet V} {Q : Pairing T}

def single (Q : Pairing T) (hb : D.blocks = {t}) (u : T) : Paint Q D where
  dye _ := ⟨u,Function.invFun t⟩
  inj s hs := by
    rw [hb,mem_singleton] at hs
    subst s
    have hi := Function.leftInverse_invFun (D.simple t (by simp [hb]))
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    change Function.invFun t (t i) = Function.invFun t (t j) at e
    rw [hi,hi] at e
    exact congrArg t e
  across s hs w hw ne := by
    simp [hb] at hs hw
    exact (ne (hs.trans hw.symm)).elim

variable [Nonempty V] (f : V ↪ W) (p : Paint Q D)

def extended (t : Tet W) : Dye T W :=
  let d := p.dye (Function.invFun f ∘ t)
  ⟨d.tag,d.num ∘ Function.invFun f⟩

theorem extended_eq (t : Tet V) :
    p.extended f (f ∘ t) =
    ⟨(p.dye t).tag,(p.dye t).num ∘ Function.invFun f⟩ := by
  have he : Function.invFun f ∘ (f ∘ t) = t := by
    funext i
    exact Function.leftInverse_invFun f.injective (t i)
  simp [extended,he]

def enlarge : Paint Q (Combinatorics.enlarge f D) where
  dye := p.extended f
  inj := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    rw [p.extended_eq]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    simp only [Function.comp_apply,Function.leftInverse_invFun f.injective _] at e
    exact congrArg f (p.inj u hu ⟨i,rfl⟩ ⟨j,rfl⟩ e)

  across := by
    intro u hu v hv ne x y z hz ha hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    obtain ⟨⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,⟨k,rfl⟩⟩ := ha
    obtain ⟨h₁,h₂,h₃,_⟩ := hz
    have H : face D (t i) (t j) (t k) := by
      exact ⟨fun h => h₁ (congrArg f h),fun h => h₂ (congrArg f h),
        fun h => h₃ (congrArg f h),t,ht,⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,⟨k,rfl⟩⟩
    have Hs : Triple s (t i) (t j) (t k) :=
      ⟨(contains_embed f _ _ _).mp hb.1,(mem_range_embed f).mp hb.2⟩
    obtain ⟨l,m,hm,h⟩ := p.across t ht s hs (fun e => ne (by rw [e])) _ _ _ H
      ⟨⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,⟨k,rfl⟩⟩ Hs
    rw [p.extended_eq,p.extended_eq]
    refine ⟨l,m,hm,?_⟩
    intro w hw
    rcases hw with rfl|rfl|rfl <;>
      simp only [Function.comp_apply,Function.leftInverse_invFun f.injective _] <;> apply h <;> simp

theorem tag_enlarge (t : Tet V) : ((p.enlarge f).dye (f ∘ t)).tag = (p.dye t).tag := by
  simp only [enlarge,p.extended_eq]

theorem num_enlarge (t : Tet V) (x : V) :
    ((p.enlarge f).dye (f ∘ t)).num (f x) = (p.dye t).num x := by
  simp only [enlarge,p.extended_eq,Function.comp_apply,Function.leftInverse_invFun f.injective _]

end CFMP7.Combinatorics.Paint
