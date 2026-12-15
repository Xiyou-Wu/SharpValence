import Lean_Code.Proofs.Cover.Incidence

/-! R2 §3 lines 378–385. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Realization CFMP7.Spec
open Set Function Truncated Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) {src : Stage A} (s : Series A)

theorem extend_inj (a : Code) : Injective (extend a) := by
  intro x y he
  apply Subtype.ext
  funext i
  exact (eval a x i).symm.trans ((congrFun he _).trans (eval a y i))

theorem absent_zero {a b : Code} {x y : Model} (he : extend a x = extend b y)
    (i : Idx) (hi : a i ∉ range b) : x.val i = 0 :=
  (eval a x i).symm.trans ((congrFun he _).trans (outside hi y))

theorem same_cell (hf : NoFlip P) {n : ℕ} (b c : (s.stage n).Cell)
    (he : (tet b).1 = (tet c).1) (x : Model)
    (hx : extend (code r b) x = extend (code r c) x) : b = c := by
  by_contra ne
  obtain ⟨i,hi⟩ := code_missing r ne
  have hz := absent_zero hx i hi
  have unique (j : Idx) (h : x.val j = 0) : j = i :=
    by_contra fun hun => ne (agree_pair r s hf b c he x hx hun h hz)
  have hits (j) (hj : j ≠ i) : code r b j ∈ range (code r c) :=
    by_contra fun hn => hj (unique j (absent_zero hx j hn))
  obtain ⟨hm,hc⟩ := across_face r ne i hits
  have eq := extend_moved _ i hc x hz
  have same := extend_inj (code r c) (eq.trans hx)
  have hm' : P.mate (tet b).1 i = (tet b).1 := hm.symm.trans he.symm
  have fixed : P.label (tet b).1 i i = i := by
    apply unique
    rw [← same]
    simp [moved,move,hz]
  exact (P.free _ _).elim (fun h => h hm') (fun h => h fixed)

theorem chart_unique (hf : NoFlip P) (b c : Tile s) (x : Model)
    (he : label s b = label s c) (hx : chart r s b x = chart r s c x) :
    ∀ y, chart r s b y = chart r s c y := by
  obtain ⟨d,hd,ed⟩ := later r s (le_max_left b.1 c.1) b.2
  obtain ⟨a,ha,ea⟩ := later r s (le_max_right b.1 c.1) c.2
  have eg : d = a := same_cell r s hf d a (by rw [hd,ha];exact he) x (by
    rw [ed,ea]
    exact congrArg Subtype.val hx)
  have eq : code r b.2 = code r c.2 := ed.symm.trans (eg ▸ ea)
  intro y
  exact Subtype.ext (congrArg (fun z => extend z y) eq)

end CFMPA.Cover.Charts
