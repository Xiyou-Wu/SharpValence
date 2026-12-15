import Lean_Code.Proofs.Cover.RadialSum

/-! R2 §6. The radial charge on a disk and each of its eight colored
parts agree with the propagated physical ticket masses. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)


theorem combined (s) (v : Support a) :
    (F a).b0 s v + ∑ i, ∑ k, (F a).bc s i k v = a.flow.b (side s) v.val := by
  rw [←split_visit,perturb]
  let f := F a
  change ((∑ u, ∑ j, plain u j * (f.enter s u v + f.leave s u j v)) +
      ∑ i, ∑ _k : Bool, 0.028 * f.enter s (apex i) v) +
      (∑ i, ∑ k, 0.028 * f.leave s (apex i) (endpt i k) v) = _
  simp only [mul_add,sum_add_distrib,add_assoc,f]

theorem dye_ticket (s i k) (x : root.Ticket) :
    dyeStart s i k x = if ticket s true (apex i) (endpt i k) = x then 0.028 else 0 := by
  have he : endpt i k = endpoint i k := by cases k <;> rfl
  have hs : slot (apex i) (endpt i k) = if k then 0 else 3 := by
    cases k <;> simp [slot,apex,endpt]
  let y := ticket s true (apex i) (endpt i k)
  have hy : y.parent = some (s,endpoint i k) := (parent ..).trans (by rw [he])
  have hg : y.role = true := role ..
  have hj : y.slot = if k then 0 else 3 := (where_at s true (charged_live i k)).trans hs
  unfold dyeStart
  have e : (x.parent = some (s,endpoint i k) ∧ x.role = true ∧
      x.slot = if k then 0 else 3) ↔ y = x := by
    rw [←hy,←hj,←hg]
    cases x
    generalize y = z
    cases z
    simp [and_comm,eq_comm]
  exact if_congr e rfl rfl

theorem dye_test (s i k) (v : V) :
    0.028 * tail a v (seed s (outlet s (apex i) (endpt i k))) =
      a.flow.after 1 (dye s i k) v := by
  obtain ⟨c,hc,_⟩ := tail_apply a v (dyeStart s i k)
  have he := tail_test a s (outlet s (apex i) (endpt i k)) v c hc
  rw [out_mass,outlet_test] at he
  rw [mul_left_cancel₀ (charged_live i k).ne' he]
  change _ = tail a v (dyeStart s i k)
  rw [hc]
  symm
  have D (x : X 1) : dyeStart s i k x = if (ticket s true (apex i) (endpt i k) : X 1) = x then 0.028 else 0 := by
    rw [dye_ticket]
  simp [D,ite_mul]

theorem colored_eq (s i k) (v : Support a) (h : v ∉ (F a).level) :
    (F a).bc s i k v = a.flow.after 1 (dye s i k) v.val := by
  have e : (F a).indicator s ((F a).apex s i) v = 0 := by
    refine if_neg fun he => h ?_
    exact mem_image.mpr ⟨(s,_),mem_univ _,he⟩
  rw [Annulus.Flow.bc,Annulus.Flow.leave,e,zero_div,add_zero]
  exact dye_test a s i k v.val

end CFMPA.Radial
