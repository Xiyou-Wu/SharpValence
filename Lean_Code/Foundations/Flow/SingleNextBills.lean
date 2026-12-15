import Lean_Code.Foundations.Flow.SingleNextTicket

namespace CFMP7.Flow.Wave.Frame.Menu
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V}
  {src dst tip : V} {batch : Batch V} {core : Set V} {frame : Frame D core src dst batch}
  (menu : frame.Menu) {bills : List Flow.Edge}

theorem funds_iff (key : Fin menu.count) (port : menu.plan.Port) :
    menu.moves.funds key port ↔ menu.plan.lands port = (menu.point key).2 ∧
      (menu.first port = (menu.point key).1 ∨ menu.last port = (menu.point key).1) := by
  have he : menu.moves.toEdge = menu.tag := menu.nextLines.choose_spec.1
  rw [Schedule.Successors.funds,he,menu.tag_iff,menu.tag_iff,Prod.ext_iff,Prod.ext_iff]
  change (menu.first port = _ ∧ menu.plan.lands port = _) ∨
    (menu.last port = _ ∧ menu.plan.lands port = _) ↔ _
  tauto

theorem pays_iff (key : Fin menu.count) (port : menu.plan.Port) :
    menu.pays (menu.point key).1 (menu.point key).2 port ↔
      menu.moves.funds key port ∧ value (menu.plan.inlet port) ≠ 0 := by
  rw [pays,Schedule.hits,menu.funds_iff]
  tauto

variable {menu}

theorem payment_eq {key : Fin menu.count} {weight : ℝ}
    (paid : menu.amount (menu.point key).1 (menu.point key).2 weight) :
    edgeMass menu.plan.next.mid menu.plan.next.w menu.moves.read key = weight := by
  let pay := menu.pays (menu.point key).1 (menu.point key).2
  have he : univ.filter pay = (menu.moves.donors key).filter (fun port => value (menu.plan.inlet port) ≠ 0) := by
    ext port
    simp only [mem_filter,mem_univ,true_and,pay,menu.pays_iff,Schedule.Successors.donors,
      Schedule.Successors.funds]
  rw [menu.separated.received,← sum_filter_of_ne (p := fun port => value (menu.plan.inlet port) ≠ 0)
    (fun _ _ hn => hn),← he]
  rcases paid with ⟨port,only,rfl⟩|⟨one,two,ne,only,rfl⟩
  · have eq : univ.filter pay = {port} := by ext; simp [pay,only]
    rw [eq,sum_singleton]
  have eq : univ.filter pay = {one,two} := by ext; simp [pay,only]
  rw [eq,sum_insert (by simpa using ne),sum_singleton]

theorem covered {key : Fin menu.count} {bill : Flow.Edge} {rows : Fin menu.count → Row}
    (positive : ∀ port, value (menu.plan.inlet port) ≠ 0) (price : bill.1 = rows key)
    (paid : menu.amount (menu.point key).1 (menu.point key).2 bill.2) :
    menu.moves.covers rows key bill := by
  refine ⟨price,?_⟩
  have exactPay (port) : menu.pays (menu.point key).1 (menu.point key).2 port ↔ menu.moves.funds key port :=
    (menu.pays_iff key port).trans (and_iff_left (positive port))
  simpa only [amount,exactPay] using paid

theorem added_of_hit (hw : ∀ path, 0 ≤ batch.w path) (receipts : menu.plan.Receipts)
    {port : menu.plan.Port} (hit : menu.plan.hits tip port) : tip ∈ menu.plan.added := by
  have old : tip ∉ support batch.mid batch.w := by rw [← hit.1]; exact menu.fresh _ _
  refine mem_sdiff.mpr ⟨(through_pos _ _ (menu.plan.nonneg hw) tip).mp ?_,old⟩
  change 0 < load menu.plan.next tip
  rw [receipts.fresh_amount hw old,Schedule.Receipts.recv,List.map_map,
    ← List.sum_toFinset _ (receipts.once tip)]
  refine sum_pos ?_ ⟨port,List.mem_toFinset.mpr ((receipts.exact_ports _ _).mpr hit)⟩
  intro test mem
  have mass : 0 ≤ edgeMass batch.mid batch.w menu.plan.read test.1 := by
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> first | apply hw | exact le_rfl
  exact lt_of_le_of_ne (mul_nonneg mass (fraction_nonneg _ _))
    ((receipts.exact_ports _ _).mp (List.mem_toFinset.mp mem)).2.symm

def Ready.source (ready : menu.Ready) (key : Fin menu.count) := (ready.used key).choose

def Ready.rates (ready : menu.Ready) (key : Fin menu.count) :=
  menu.quoteRow (ready.source key) (menu.point key).1

structure Allocation (ready : menu.Ready) (charge : menu.plan.Charges bills) where
  slot : Fin menu.count → Fin charge.next.length
  inj : Function.Injective slot
  priced : ∀ key, (charge.next.get (slot key)).1 = ready.rates key
  funded : ∀ key, menu.amount (menu.point key).1 (menu.point key).2 (charge.next.get (slot key)).2

theorem Ready.allocate (ready : menu.Ready) (hw : ∀ path, 0 ≤ batch.w path)
    (available : menu.plan.bills.Subperm bills) :
    ∃ charge : menu.plan.Charges bills, Nonempty (Allocation ready charge) := by
  choose ports out valid using ready.cash
  let receipts : menu.plan.Receipts := ⟨ports,fun _ => (valid _).nodup,fun _ => (valid _).exactHits⟩
  let charge : menu.plan.Charges bills :=
    ⟨receipts,available,fun tip => (out tip).map Prod.snd,fun tip => (valid tip).legal⟩
  let book := menu.plan.added.toList.flatMap fun tip =>
    (out tip).map fun item => ((item.1,tip),item.2)
  have claim (key : Fin menu.count) : ∃ pos : Fin book.length, (book.get pos).1 = menu.point key ∧
      (book.get pos).2.1 = ready.rates key ∧
      menu.amount (menu.point key).1 (menu.point key).2 (book.get pos).2.2 := by
    have pay := (ready.used key).choose_spec
    obtain ⟨bill,mem,price,mass⟩ := (valid _).serves _ _ pay
    have existsAt : (menu.point key,bill) ∈ book := List.mem_flatMap.mpr
      ⟨_,mem_toList.mpr (added_of_hit hw receipts pay.1),List.mem_map.mpr ⟨_,mem,rfl⟩⟩
    obtain ⟨pos,hp⟩ := List.mem_iff_get.mp existsAt
    exact ⟨pos,by rw [hp]; exact ⟨rfl,price,mass⟩⟩
  choose pos hp using claim
  have project : book.map Prod.snd = charge.next := by
    unfold book
    rw [List.map_flatMap]
    simp only [List.map_map]
    rfl
  let shift : Fin book.length ≃ Fin charge.next.length := finCongr (by rw [← project,List.length_map])
  have lookup (idx) : charge.next.get (shift idx) = (book.get idx).2 := by
    simp [shift,List.get_eq_getElem,← project]
  refine ⟨charge,⟨shift ∘ pos,?_,?_,?_⟩⟩
  · intro left right he
    have eq : pos left = pos right := shift.injective he
    apply menu.index.symm.injective
    apply Subtype.ext
    exact (hp left).1.symm.trans (eq.symm ▸ (hp right).1)
  · intro key; rw [Function.comp_apply,lookup]; exact (hp key).2.1
  intro key; rw [Function.comp_apply,lookup]; exact (hp key).2.2

theorem Allocation.available {ready : menu.Ready} {charge : menu.plan.Charges bills}
    (alloc : Allocation ready charge) {hw : ∀ path, 0 ≤ batch.w path}
    (next : (menu.advance hw).Menu) (rows : next.rows = ready.rates) :
    next.plan.bills.Subperm charge.next := by
  have eq (idx : Fin menu.count) : next.plan.bill idx = charge.next.get (alloc.slot idx) := by
    refine Prod.ext ?_ (payment_eq (alloc.funded idx))
    exact (congrFun rows idx).trans (alloc.priced idx).symm
  let slots := (univ : Finset (Fin menu.count)).toList.map alloc.slot
  have nodup : slots.Nodup := (nodup_toList _).map alloc.inj
  have sub : slots ⊆ List.ofFn (id : Fin charge.next.length → Fin charge.next.length) :=
    fun idx _ => List.mem_ofFn.mpr ⟨idx,rfl⟩
  obtain ⟨list,perm,sublist⟩ := nodup.subperm sub
  have bound := sublist.map charge.next.get
  rw [List.map_ofFn,Function.comp_id,List.ofFn_get] at bound
  have proj := perm.map charge.next.get
  change ((univ : Finset (Fin menu.count)).toList.map next.plan.bill).Subperm charge.next
  rw [show next.plan.bill = charge.next.get ∘ alloc.slot from funext eq,← List.map_map]
  exact ⟨_,proj,bound⟩

theorem used_of_pos (full : ∀ port, value (menu.plan.inlet port) ≠ 0) (key : Fin menu.count) :
    ∃ port, menu.pays (menu.point key).1 (menu.point key).2 port := by
  obtain ⟨idx,slot,rev,eq⟩ := (mem_filter.mp (menu.index.symm key).property).2.2
  have tag := (menu.tag_iff idx slot rev key).mpr eq.symm
  refine ⟨(idx,slot),(menu.pays_iff _ _).mpr ⟨?_,full _⟩⟩
  have he : menu.moves.toEdge = menu.tag := menu.nextLines.choose_spec.1
  rw [Schedule.Successors.funds,he]
  cases rev
  · exact .inl tag
  exact .inr tag

theorem shared_of_binary (ordinary : ∀ idx, regular (menu.rows idx)) (bin : menu.plan.Binary)
    (tip port) (hit : menu.plan.hits tip port) (both : menu.doubled tip) : ¬port.2 < 2 := by
  intro lt
  obtain ⟨one,two,ha,hb,ne⟩ := both
  have hi : 4.670 ≤ cost (menu.rows port.1) port.2 := by
    have partner : ∃ other, menu.plan.hits tip other ∧ port ≠ other := by
      by_cases he : port = one
      · exact ⟨_,hb,he.symm ▸ ne⟩
      exact ⟨_,ha,he⟩
    obtain ⟨other,ht,neq⟩ := partner
    rcases (bin _ _ _ hit ht neq).1 with ⟨side,high,_⟩|⟨side,_,high⟩
    · exact (D_pos side).2.1.trans high
    exact (D_pos side).2.2.trans high
  have ok := ordinary port.1
  have slots : port.2 = 0 ∨ port.2 = 1 := by omega
  generalize menu.rows port.1 = row at ok hi
  rcases slots with eq|eq <;> rw [eq] at hi <;> cases row <;> first | contradiction | norm_num [cost] at hi

end
end CFMP7.Flow.Wave.Frame.Menu
