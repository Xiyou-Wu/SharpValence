import Lean_Code.Foundations.Flow.SingleNextBills

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset Spokes Frame.Menu
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V}
  {src dst tip : V} {marks : Fin 7 → V} {pick : I → Fin 4 → V}
  {batch : Batch V} {core : Set V} {frame : Frame D core src dst batch}
  {menu : frame.Menu}

theorem Frame.Menu.Ready.price (ready : menu.Ready) {key : Fin menu.count} {port : menu.plan.Port}
    (pay : menu.pays (menu.point key).1 (menu.point key).2 port) :
    ready.rates key = menu.quoteRow port (menu.point key).1 := by
  have used : menu.pays (menu.point key).1 (menu.point key).2 (ready.source key) := (ready.used key).choose_spec
  by_cases he : ready.source key = port
  · rw [rates,he]
  have double : menu.doubled (menu.point key).2 := ⟨_,_,used.1,pay.1,he⟩
  simp only [rates,quoteRow,if_neg (ready.shared _ _ used.1 double),if_neg (ready.shared _ _ pay.1 double),
    used.1.1,pay.1.1,common used.1 pay.1]

theorem Frame.Menu.Ready.ordinaryNext (ready : menu.Ready) (key : Fin menu.count) :
    regular (ready.rates key) := by
  unfold rates quoteRow
  split_ifs <;> trivial

theorem Frame.Menu.Ready.positive (ready : menu.Ready) (hw : ∀ path, 0 ≤ batch.w path)
    (key : Fin menu.count) : 0 < edgeMass menu.plan.next.mid menu.plan.next.w menu.moves.read key := by
  obtain ⟨port,pay⟩ := ready.used key
  obtain ⟨fund,ne⟩ := (menu.pays_iff _ _).mp pay
  have good (test : menu.plan.Port) : 0 ≤ value (menu.plan.inlet test) := by
    apply mul_nonneg _ (fraction_nonneg _ _)
    change 0 ≤ edgeMass batch.mid batch.w frame.read test.1
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> first | apply hw | exact le_rfl
  rw [menu.separated.received]
  exact (lt_of_le_of_ne (good port) ne.symm).trans_le
    (single_le_sum (fun test _ => good test) (mem_filter.mpr ⟨mem_univ _,fund⟩ : port ∈ menu.moves.donors key))

namespace Start
variable (initial : Start D src dst marks pick)

theorem full (port : initial.firstMenu.plan.Port) : value (initial.firstMenu.plan.inlet port) ≠ 0 := by
  change value (((schedule marks (activeSpokes D src dst marks) pick).bill port.1),port.2) ≠ 0
  rw [Spokes.bill]
  have ratePos := (rate_bounds (.two .N .N)).1
  apply mul_ne_zero (by norm_num : (1:ℝ)/7 ≠ 0)
  refine mul_ne_zero ratePos.ne' (inv_ne_zero ?_)
  generalize port.2 = pos
  fin_cases pos <;> norm_num [cost,Flow.D,ratio]

theorem separate : initial.firstMenu.Distinct := by
  intro tip one two ha hb eq
  refine Prod.ext eq ?_
  let idx := (number (activeSpokes D src dst marks)).symm one.1
  have he : pick idx.val one.2 = pick ((number (activeSpokes D src dst marks)).symm two.1).val two.2 :=
    ha.1.trans hb.1.symm
  rw [← eq] at he
  exact (initial.arms _ idx.property).1 he

theorem ready : initial.firstMenu.Ready := by
  have bin : initial.firstMenu.plan.Binary := initial.layout.binary
  have ordinary : ∀ idx, regular (initial.firstMenu.rows idx) := fun _ => trivial
  exact ⟨ordinary,bin,initial.separate,shared_of_binary ordinary bin,used_of_pos initial.full⟩

abbrev prices := initial.ready.rates

theorem listPrice {key : Fin initial.firstMenu.count} {port : initial.firstMenu.plan.Port}
    (pay : initial.firstMenu.pays (initial.firstMenu.point key).1 (initial.firstMenu.point key).2 port) :
    initial.prices key =
      if port.2 < 2 then
        if initial.firstMenu.first port = (initial.firstMenu.point key).1 then .two .N .M else .two .N .S
      else if initial.firstMenu.first port = (initial.firstMenu.point key).1 ∧
        initial.firstMenu.doubled (initial.firstMenu.point key).2 then .merge else .single := by
  rw [prices,initial.ready.price pay,quoteRow,pay.1.1]
  rfl

theorem booked : ∃ charge : initial.firstMenu.plan.Charges singleSeed,
    ∃ slot : Fin initial.firstMenu.count → Fin charge.next.length,
      Function.Injective slot ∧ ∀ key, initial.firstMenu.moves.covers initial.prices key (charge.next.get (slot key)) := by
  obtain ⟨charge,⟨alloc⟩⟩ := initial.ready.allocate (nonneg marks)
    (Spokes.bills marks (activeSpokes D src dst marks) pick)
  exact ⟨charge,alloc.slot,alloc.inj,fun key => covered initial.full (alloc.priced key) (alloc.funded key)⟩

theorem paySecond (hl : LongConstruction D) (next : initial.second.Menu)
    (rows : next.rows = initial.prices) (pairs : next.PairPrices) (unique : next.Distinct) :
    ∃ charge : initial.firstMenu.plan.Charges singleSeed, Nonempty (next.plan.Charges charge.next) := by
  obtain ⟨charge,slot,inj,tickets⟩ := initial.booked
  exact ⟨charge,initial.secondPaid hl next pairs unique slot inj (by rw [rows]; exact tickets)⟩

end Start
end
end CFMP7.Flow.Wave
