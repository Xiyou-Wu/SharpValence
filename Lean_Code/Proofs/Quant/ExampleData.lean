import Lean_Code.Proofs.Quant.Joint

/-! R2 L721–733. The retained zero at the end of the radial list.
All real equalities use the actual weights, in units of one. -/
noncomputable section
namespace CFMPA.Quant.Physical.Example
open Tower.Address
open scoped Classical
variable (s : Bool)

def far (b : Bool) : root.Ticket :=
  ⟨some (s,5),b,3,by exact le_rfl,by
    rintro u _ ⟨_,h,_⟩; simp [Omit,Fin.ext_iff] at h⟩

def endSlot (b : Bool) (j : Fin 3) : root.Ticket :=
  ⟨some (s,6),b,j.val,j.isLt.le,by
    rintro u e ⟨_,h,_⟩
    change j.val = tip 3 u at e
    rcases h with ⟨he,_⟩|⟨_,rfl⟩
    · exact (show (6:Fin 7) ≠ 0 by decide) he
    exact (Nat.ne_of_lt j.isLt) e⟩

def W := far s false
def W' := endSlot s false 0
def Z := endSlot s false 1
def T := endSlot s false 2

theorem near : root.equivalent (W s) (W' s) :=
  .inr ⟨rfl,rfl,true,false,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem omitted (y : root.Ticket) (hp : y.parent = some (s,6)) : y.slot ≠ 3 := by
  intro he
  refine y.ok true (by rw [hp];exact he) ?_
  rw [hp]
  exact ⟨true,Or.inr ⟨rfl,rfl⟩,rfl⟩

theorem mark : (p 1).mark (endSlot s true 2) true false :=
  ⟨rfl,⟨Or.inr ⟨rfl,rfl⟩,rfl⟩,rfl⟩

theorem first_types :
    style 1 (W s) = Style.middle true ∧ style 1 (W' s) = Style.middle true ∧
    style 1 (Z s) = Style.middle false ∧ style 1 (T s) = Style.free true ∧
    style 1 (endSlot s true 0) = Style.outside false ∧
    style 1 (endSlot s true 1) = Style.middle false ∧
    style 1 (endSlot s true 2) = Style.cut true := by
  have h (x : root.Ticket) (j : Fin 7) (e : x.parent = some (s,j)) : style 1 x = (Style.radial j).spawn x.role x.slot := by
    change (style 0 x.parent).spawn _ _ = _
    rw [e]; rfl
  have hf (b) := h (far s b) 5 rfl
  have hg (b i) := h (endSlot s b i) 6 rfl
  simp only [W,W',Z,T,hf,hg]
  norm_num [W,W',Z,T,far,endSlot,Style.spawn,Style.last,Style.mark,Omit,
    Style.openEnd,Fin.ext_iff,StepTo]

theorem first_shares (b : Bool) :
    radial s 1 (far s b) = 0.047 ∧ radial s 1 (endSlot s b 0) = 0 ∧
    radial s 1 (endSlot s b 1) = 0.025 ∧ radial s 1 (endSlot s b 2) = 0.025 := by
  have hf (b) := CFMPA.Radial.mass_at (x := far s b) (s := s) (j := 5) rfl
  have hg (b i) := CFMPA.Radial.mass_at (x := endSlot s b i) (s := s) (j := 6) rfl
  unfold radial
  simp only [CFMPA.Radial.side] at hf hg
  simp only [hf,hg]
  norm_num [CFMPA.Radial.entry,Style.value,far,endSlot,
    Fin.ext_iff]

def plus (b : Bool) : (p 1).Ticket :=
  ⟨W s,b,2,le_rfl,by rintro u _ ⟨_,_,⟨h,_⟩,_⟩;simp [Omit,Fin.ext_iff] at h⟩

def minus (b : Bool) : (p 1).Ticket :=
  ⟨Z s,b,0,Nat.zero_le _,by
    rintro u _ ⟨_,_,⟨h,_⟩,ht⟩
    rcases h with ⟨hh,_⟩|⟨_,rfl⟩
    · exact (show (6:Fin 7) ≠ 0 by decide) hh
    contradiction⟩

theorem paired : (p 1).equivalent (plus s false) (minus s false) := by
  refine .inr ⟨rfl,rfl,true,false,rfl,rfl,rfl,rfl,rfl,W' s,Z s,near s,
    root.equivalent_refl _,⟨rfl,rfl⟩,rfl,rfl⟩

theorem second_types :
    style 2 (plus s false) = Style.middle true ∧ style 2 (minus s false) = Style.middle true := by
  have he := (labeled 1).pass (paired s)
  rw [←he,and_self,spawned]
  change (style 1 (W s)).spawn false 2 = _
  rw [(first_types s).1]
  rfl

theorem rates : share 1 (plus s false) = 0.27 ∧ share 1 (minus s false) = 0.16 := by
  change (style 1 (W s)).rate 2 = _ ∧ (style 1 (Z s)).rate 0 = _
  rw [(first_types s).1,(first_types s).2.2.1]
  norm_num [Style.rate,Style.value,shares]

theorem second_shares :
    radial s 2 (plus s false) = 0.01269 ∧ radial s 2 (minus s false) = 0.004 := by
  change radial s 1 (W s) * share 1 (plus s false) = _ ∧ radial s 1 (Z s) * share 1 (minus s false) = _
  rw [(rates s).1,(rates s).2]
  unfold W Z
  rw [(first_shares s false).1,(first_shares s false).2.2.1]
  norm_num

end CFMPA.Quant.Physical.Example
