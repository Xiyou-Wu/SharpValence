import Lean_Code.Foundations.Flow.SingleStepProjection

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {core : Set V} {src dst pivot left right tip : V}

def ringUp (D : Ball.Complex V) (core : Set V) : Set V :=
  {tip | tip ∈ core ∨ ∃ left ∈ core, ∃ right ∈ core, left ≠ right ∧ Edge D tip left ∧ Edge D tip right}

def Bud (D : Ball.Complex V) (core : Set V) (tip : V) :=
  tip ∈ ringUp D core ∧ tip ∉ core

theorem Bud.other (bud : Bud D core tip) (src : V) :
    ∃ dst ∈ core, dst ≠ src ∧ Edge D tip dst := by
  obtain ⟨left,hl,right,hr,ne,el,er⟩ := bud.1.resolve_left bud.2
  by_cases he : left = src
  · subst src; exact ⟨_,hr,ne.symm,er⟩
  exact ⟨_,hl,he,el⟩

theorem Joined.ringUp (joined : Joined (Edge D) core) : Joined (Edge D) (ringUp D core) := by
  intro mark pass src hs start dst hd
  have beginAt : ∃ point ∈ core, mark point := by
    by_cases mem : src ∈ core
    · exact ⟨_,mem,start⟩
    obtain ⟨left,hl,_,_,_,el,_⟩ := hs.resolve_left mem
    exact ⟨_,hl,pass hs (.inl hl) el start⟩
  obtain ⟨point,hm,good⟩ := beginAt
  have all := joined mark (fun {_ _} ha hb adj => pass (.inl ha) (.inl hb) adj) hm good
  by_cases mem : dst ∈ core
  · exact all mem
  obtain ⟨left,hl,_,_,_,el,_⟩ := hd.resolve_left mem
  exact pass (.inl hl) hd el.flip (all hl)

structure Strip (D : Ball.Complex V) (core : Set V) : Prop where
  joined : Joined (Edge D) core
  tight : Tight D core
  overlap : ∀ ⦃src dst pivot⦄, Bud D core src → Bud D core dst → Edge D src dst →
    pivot ∈ core → Edge D src pivot → Edge D dst pivot →
    ∃ other ∈ core, other ≠ pivot ∧ Edge D src other ∧ Edge D dst other

theorem strip_of_detour (hl : LongConstruction D) (joined : Joined (Edge D) core) (tight : Tight D core)
    (detour : ∀ ⦃left right pivot⦄, left ∈ core → right ∈ core → ¬Close D left right →
      ∃ mid ∈ core, mid ≠ pivot ∧ Edge D mid left ∧ Edge D mid right) : Strip D core := by
  refine ⟨joined,tight,?_⟩
  intro src dst pivot hs hd adj _ _ _
  obtain ⟨left,ha,ane,sa⟩ := hs.other pivot
  obtain ⟨right,hb,bne,db⟩ := hd.other pivot
  by_cases da : Edge D dst left
  · exact ⟨_,ha,ane,sa,da⟩
  by_cases sb : Edge D src right
  · exact ⟨_,hb,bne,sb,db⟩
  have sn {point} (mem : point ∈ core) : src ≠ point := by rintro rfl; exact hs.2 mem
  have dn {point} (mem : point ∈ core) : dst ≠ point := by rintro rfl; exact hd.2 mem
  have far : ¬Close D left right := by
    rintro (he|he)
    · subst right; contradiction
    exact (square (from_long hl) hl.shell adj db he.flip sa.flip (sn hb) (dn ha)).elim sb da
  obtain ⟨mid,hm,ne,ma,mb⟩ := detour (pivot := pivot) ha hb far
  have ab : left ≠ right := fun he => far (.inl he)
  have clash := pentagon (from_long hl) hl.shell adj db mb.flip ma sa.flip
    (sn hb) (dn hm) ab.symm (sn hm).symm (dn ha).symm
  have getBoth (se : Edge D src mid) (de : Edge D dst mid) :
      ∃ other ∈ core, other ≠ pivot ∧ Edge D src other ∧ Edge D dst other := ⟨_,hm,ne,se,de⟩
  rcases clash with he|he|he|he|he
  · contradiction
  · exact getBoth ((square (from_long hl) hl.shell adj he ma sa.flip (sn hm) (dn ha)).resolve_right da) he
  · exact (far (.inr he.flip)).elim
  · exact getBoth he.flip ((square (from_long hl) hl.shell adj.flip he.flip mb db.flip
      (dn hm) (sn hb)).resolve_right sb)
  exact (da he.flip).elim

def hub (D : Ball.Complex V) (left right : V) : Set V :=
  {point | Close D left point ∧ Close D right point}

theorem hub_strip (hl : LongConstruction D) (axis : Edge D left right) :
    Strip D (hub D left right) := by
  have le : left ∈ hub D left right := ⟨.inl rfl,.inr axis.flip⟩
  have re : right ∈ hub D left right := ⟨.inr axis,.inl rfl⟩
  have through {src dst pole : V} (ha : Close D pole src) (hb : Close D pole dst)
      (hn : ¬Close D src dst) : Edge D pole src ∧ Edge D pole dst := by
    rcases ha with he|he
    · subst src; contradiction
    rcases hb with eq|eq
    · subst dst; exact (hn (.inr he.flip)).elim
    exact ⟨he,eq⟩
  apply strip_of_detour hl
  · intro mark pass src hs start dst hd
    have middle : mark left := by
      rcases hs.1 with he|he
      · exact he ▸ start
      exact pass hs le he.flip start
    rcases hd.1 with he|he
    · exact he ▸ middle
    exact pass le hd he middle
  · intro tip src dst _ out hs hd _ ts td _ _
    by_contra hn
    have see {pole} (ha : Close D pole src) (hb : Close D pole dst) : Close D pole tip := by
      obtain ⟨ps,pd⟩ := through ha hb hn
      by_cases he : pole = tip
      · exact .inl he
      exact .inr ((square (from_long hl) hl.shell ps ts.flip td pd.flip he (fun eq => hn (.inl eq))).resolve_right
        (fun adj => hn (.inr adj)))
    exact out ⟨see hs.1 hd.1,see hs.2 hd.2⟩
  intro src dst pivot hs hd hn
  by_cases he : left = pivot
  · subst pivot; exact ⟨_,re,axis.1.symm,through hs.2 hd.2 hn⟩
  exact ⟨_,le,he,through hs.1 hd.1 hn⟩

end
end CFMP7.Flow.Wave
