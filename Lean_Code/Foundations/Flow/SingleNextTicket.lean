import Lean_Code.Foundations.Flow.SingleStep

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section

def twin : Row → Joint
  | .merge => .j3 .left .left
  | .single => .j3single .left
  | _ => .j2 .left

def regular : Row → Prop
  | .two .. | .merge | .single => True
  | _ => False

theorem tariff {row : Row} (ok : regular row) (pos : Fin 4) :
    if pos < 2 then pos = 1 ∧ cost row pos = 0 ∨ privateCost (twin row) ≤ cost row pos
    else 3.816 ≤ cost row pos := by
  cases row with
  | two left right =>
    have low (side : Side) : 3.816 ≤ Flow.D (ratio side) :=
      le_trans (by norm_num) (D_pos side).2.1
    fin_cases pos
    · rw [if_pos (by decide)]; right; exact le_rfl
    · rw [if_pos (by decide)]; right; exact le_rfl
    · rw [if_neg (by decide)]; exact low left
    · rw [if_neg (by decide)]; exact low right
  | merge | single => fin_cases pos <;> norm_num [twin,privateCost,cost,Flow.D,ratio] <;> decide
  | _ => contradiction

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V}
  {src dst tip base : V} {batch : Batch V} {core : Set V} {frame : Frame D core src dst batch}

namespace Frame.Menu
variable (menu : frame.Menu)

def first (port : menu.plan.Port) := (frame.pairs port.1).1
def last (port : menu.plan.Port) := (frame.pairs port.1).2

def pays (base tip : V) (port : menu.plan.Port) :=
  menu.plan.hits tip port ∧ (menu.first port = base ∨ menu.last port = base)

def doubled (tip : V) := ∃ one two, menu.plan.hits tip one ∧ menu.plan.hits tip two ∧ one ≠ two

def quoteRow (port : menu.plan.Port) (base : V) : Row :=
  if port.2 < 2 then
    if menu.first port = base then firstRow (twin (menu.rows port.1))
    else secondRow (twin (menu.rows port.1))
  else if menu.first port = base ∧ menu.doubled (menu.plan.lands port) then .merge else .single

structure Ready : Prop where
  ordinary : ∀ idx, regular (menu.rows idx)
  binary : menu.plan.Binary
  distinct : menu.Distinct
  shared : ∀ tip port, menu.plan.hits tip port → menu.doubled tip → ¬port.2 < 2
  used : ∀ key, ∃ port, menu.pays (menu.point key).1 (menu.point key).2 port

def amount (base tip : V) (weight : ℝ) :=
  (∃ port, (∀ test, menu.pays base tip test ↔ test = port) ∧ weight = value (menu.plan.inlet port)) ∨
  (∃ one two, one ≠ two ∧ (∀ test, menu.pays base tip test ↔ test = one ∨ test = two) ∧
    weight = value (menu.plan.inlet one) + value (menu.plan.inlet two))

structure Cash (tip : V) (ports : List menu.plan.Port) (out : List (V × Flow.Edge)) : Prop where
  nodup : ports.Nodup
  exactHits : ∀ port, port ∈ ports ↔ menu.plan.hits tip port
  legal : ports.map menu.plan.inlet ≠ [] → Fan (ports.map menu.plan.inlet) (out.map Prod.snd)
    (((ports.map menu.plan.inlet).map value).sum)
  serves : ∀ base port, menu.pays base tip port → ∃ bill, (base,bill) ∈ out ∧
    bill.1 = menu.quoteRow port base ∧ menu.amount base tip bill.2

variable {menu} {one two : menu.plan.Port}

theorem ends_ne (port : menu.plan.Port) : menu.first port ≠ menu.last port := (frame.active port.1).1

theorem landed (hit : menu.plan.hits tip one) :
    tip ∈ openPorts D core (menu.first one) (menu.last one) := by
  rw [← hit.1]; exact menu.openAt _ _

theorem common (ha : menu.plan.hits tip one) (hb : menu.plan.hits tip two) :
    menu.first one = menu.first two :=
  same_pole (frame.spans _) (frame.spans _) (landed ha) (landed hb)

theorem alone (pay : menu.pays base tip one) (only : ∀ test, menu.pays base tip test → test = one) :
    menu.amount base tip (value (menu.plan.inlet one)) :=
  .inl ⟨one,fun test => ⟨only test,by rintro rfl; exact pay⟩,rfl⟩

theorem Ready.singleton (ready : menu.Ready) (hit : menu.plan.hits tip one)
    (only : ∀ test, menu.plan.hits tip test → test = one) :
    ∃ out, menu.Cash tip [one] out := by
  have notBoth : ¬menu.doubled (menu.plan.lands one) := by
    rw [hit.1]
    rintro ⟨left,right,hl,hr,ne⟩
    exact ne ((only _ hl).trans (only _ hr).symm)
  let weight := value (menu.plan.inlet one)
  let out := [(menu.first one,menu.quoteRow one (menu.first one),weight),
    (menu.last one,menu.quoteRow one (menu.last one),weight)]
  refine ⟨out,by simp,fun test => ?_,?_,?_⟩
  · rw [List.mem_singleton]
    exact ⟨by rintro rfl; exact hit,only _⟩
  · intro _
    have price := tariff (ready.ordinary one.1) one.2
    simp only [out,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    by_cases priv : one.2 < 2
    · rw [if_pos priv] at price
      have hn : privateCost (twin (menu.rows one.1)) ≤ factor (menu.plan.inlet one) := by
        rcases price with ⟨_,zero⟩ | good
        · apply False.elim (hit.2 _)
          change _ * fraction (menu.rows one.1) one.2 = 0
          simp [fraction,zero]
        exact good
      simp only [quoteRow,if_pos priv,if_neg (ends_ne (menu := menu) one)]
      exact Fan.priv _ _ hn
    rw [if_neg priv] at price
    simp only [quoteRow,if_neg priv,notBoth,and_false,if_false]
    exact Fan.solo _ price
  intro base port pay
  have eq := only _ pay.1
  subst port
  refine ⟨(menu.quoteRow one base,weight),?_,rfl,alone pay (fun test ht => only _ ht.1)⟩
  rcases pay.2 with rfl|rfl <;> simp [out]

theorem Ready.pair (ready : menu.Ready) (ha : menu.plan.hits tip one) (hb : menu.plan.hits tip two)
    (ne : one ≠ two) (only : ∀ test, menu.plan.hits tip test → test = one ∨ test = two)
    (fit : Fits (menu.plan.inlet one) (menu.plan.inlet two)) :
    ∃ out, menu.Cash tip [one,two] out := by
  have same := common ha hb
  have diff : menu.last one ≠ menu.last two := fun he =>
    ne (ready.distinct _ _ _ ha hb (frame.unique (Prod.ext same he)))
  have both : menu.doubled tip := ⟨one,two,ha,hb,ne⟩
  let left := value (menu.plan.inlet one)
  let right := value (menu.plan.inlet two)
  let out : List (V × Flow.Edge) := [(menu.first one,.merge,left + right),
    (menu.last one,.single,left),(menu.last two,.single,right)]
  have merged : menu.amount (menu.first one) tip (left + right) := by
    refine .inr ⟨one,two,ne,fun test => ⟨fun ht => only _ ht.1,?_⟩,rfl⟩
    rintro (rfl|rfl)
    · exact ⟨ha,.inl rfl⟩
    exact ⟨hb,.inl same.symm⟩
  have exclusive {port other : menu.plan.Port} (hit : menu.plan.hits tip port)
      (hit' : menu.plan.hits tip other) (apart : menu.last port ≠ menu.last other)
      (scope : ∀ test, menu.plan.hits tip test → test = port ∨ test = other) :
      menu.amount (menu.last port) tip (value (menu.plan.inlet port)) := by
    apply alone ⟨hit,.inr rfl⟩
    intro test ht
    refine (scope _ ht.1).resolve_right ?_
    rintro rfl
    exact ht.2.elim (fun eq => ends_ne (menu := menu) port ((common hit hit').trans eq)) (Ne.symm apart)
  refine ⟨out,by simp [ne],?_,?_,?_⟩
  · intro test
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨by rintro (rfl|rfl) <;> assumption,only _⟩
  · obtain ⟨side,high,low⟩ := fit
    intro _
    simpa [out,left,right] using Fan.pair _ _ side high low
  intro base port pay
  have price : menu.quoteRow port base = if menu.first port = base then .merge else .single := by
    simp [quoteRow,ready.shared _ _ pay.1 both,pay.1.1,both]
  rcases only _ pay.1 with he|he
  · subst port
    rcases pay.2 with rfl|rfl
    · exact ⟨_,List.mem_cons_self,by simp [price],merged⟩
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by simp [price,ends_ne (menu := menu) one],exclusive ha hb diff only⟩
  subst port
  rcases pay.2 with rfl|rfl
  · rw [← same] at price ⊢
    exact ⟨_,List.mem_cons_self,by simp [price],merged⟩
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by simp [price,ends_ne (menu := menu) two],exclusive hb ha diff.symm (fun test ht => (only test ht).symm)⟩

theorem Ready.cash (ready : menu.Ready) (tip : V) : ∃ ports out, menu.Cash tip ports out := by
  by_cases used : ∃ port, menu.plan.hits tip port
  · obtain ⟨port,hit⟩ := used
    by_cases many : ∃ other, menu.plan.hits tip other ∧ port ≠ other
    · obtain ⟨other,also,ne⟩ := many
      obtain ⟨fits,only⟩ := ready.binary _ _ _ hit also ne
      rcases fits with fit|fit
      · exact ⟨_,ready.pair hit also ne only fit⟩
      exact ⟨_,ready.pair also hit ne.symm (fun test ht => (only test ht).symm) fit⟩
    exact ⟨_,ready.singleton hit (fun test ht => by by_contra hn; exact many ⟨test,ht,Ne.symm hn⟩)⟩
  exact ⟨[],[],List.nodup_nil,fun port => by simp [show ¬menu.plan.hits tip port from fun ht => used ⟨_,ht⟩],
    by simp,fun _ _ pay => (used ⟨_,pay.1⟩).elim⟩

end Frame.Menu
end
end CFMP7.Flow.Wave
