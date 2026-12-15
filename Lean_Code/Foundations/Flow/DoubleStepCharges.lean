import Lean_Code.Foundations.Flow.DoubleStepLayout

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Curvature Combinatorics Wave Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : Ball.Complex V} {v t : Tet V} {f : Split V} {d : Map4 V}
  {X : Axis V} {z w u : V} {i j : Slot} {k l : Fin 4}

def zone : Slot → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem safe_same {a b : Fin 2} (hz : Safe D (X a) (X (bar a)) z u)
    (hw : Safe D (X b) (X (bar b)) w u) : a = b := by
  by_contra hn
  rw [other _ _ hn,show bar (bar a) = a from (other _ _ (diff a).symm).symm] at hw
  exact separate hz.1 hw.1

theorem Layout.zone (h : Layout D v f d) (hl : LongConstruction D)
    (hi : i ∈ live D v f) (hj : j ∈ live D v f) (he : d i k = d j l) : zone i = zone j := by
  have ha := h.choice i hi
  have hb := h.choice j hj
  rcases i with p | (p | p) <;> rcases j with r | (r | r) <;>
    first | rfl | (simp only [Choice] at ha hb; exfalso)
  · have hh := (hb.2 l).1
    rw [← he] at hh
    exact cross_separate h.frame hl p.2 r.2 (h.first.faces _) (h.first.away _)
      (h.second.faces _) (h.second.away _) (ha.2 k).1 hh
  · exact h.first.waist_ne h.frame hl ha k _ _ (hb l).1 he
  · have hh := (hb.2 l).1
    rw [← he] at hh
    exact cross_separate h.frame.rev hl p.2 r.2 (h.second.faces _) (h.second.away _)
      (h.first.faces _) (h.first.away _) (ha.2 k).1 hh
  · exact h.second.waist_ne h.frame.rev hl ha k _ _ (hb l).2 he
  · exact h.first.waist_ne h.frame hl hb l _ _ (ha k).1 he.symm
  exact h.second.waist_ne h.frame.rev hl hb l _ _ (ha k).2 he.symm

theorem Layout.shared (h : Layout D v f d) (hl : LongConstruction D)
    (hi : i ∈ live D v f) (hj : j ∈ live D v f) (he : d i k = d j l)
    (hk : value (ticket i,k) ≠ 0) (hl' : value (ticket j,l) ≠ 0)
    (hn : (i,k) ≠ (j,l)) :
    6.068 ≤ cost (ticket i).1 k ∧ ∀ s ∈ live D v f, ∀ m, d s m = d i k →
      (s,m) = (i,k) ∨ (s,m) = (j,l) := by
  have eq := h.zone hl hi hj he
  have ha := h.choice i hi
  have hb := h.choice j hj
  rcases i with p | (p | p) <;> rcases j with r | (r | r) <;>
    simp only [DoubleStep.zone] at eq <;> try contradiction
  · obtain ⟨hc,hh⟩ := h.first.shared hl (d:=fun p => d (.inl p)) (p:=p) (r:=r) (k:=k) (l:=l)
      ha hb (fun e => hn (congrArg (fun a : Arm × Fin 4 => (Sum.inl a.1,a.2)) e)) he
    refine ⟨hc,?_⟩
    intro s hs m hm
    have es := h.zone hl hs hi hm
    rcases s with s | (s | s) <;> simp only [DoubleStep.zone] at es <;> try contradiction
    exact (hh s (h.choice _ hs) m hm).imp
      (congrArg (fun a : Arm × Fin 4 => (Sum.inl a.1,a.2)))
      (congrArg (fun a : Arm × Fin 4 => (Sum.inl a.1,a.2)))
  · obtain ⟨hc,hh⟩ := h.second.shared hl (d:=fun p => d (.inr (.inl p))) (p:=p) (r:=r) (k:=k) (l:=l)
      ha hb (fun e => hn (congrArg (fun a : Arm × Fin 4 => (Sum.inr (Sum.inl a.1),a.2)) e)) he
    refine ⟨hc,?_⟩
    intro s hs m hm
    have es := h.zone hl hs hi hm
    rcases s with s | (s | s) <;> simp only [DoubleStep.zone] at es <;> try contradiction
    exact (hh s (h.choice _ hs) m hm).imp
      (congrArg (fun a : Arm × Fin 4 => (Sum.inr (Sum.inl a.1),a.2)))
      (congrArg (fun a : Arm × Fin 4 => (Sum.inr (Sum.inl a.1),a.2)))
  · rw [Choice] at ha hb
    have hh := hb l
    rw [← he] at hh
    have pr := pair_inj (Prod.ext (safe_same (ha k).1 hh.1) (safe_same (ha k).2 hh.2))
    subst r
    have zero (a : Fin 4) (hv : value (ticket (.inr (.inr p)),a) ≠ 0) : a = 0 := by
      fin_cases a <;> simp [ticket,value,fraction,cost] at hv ⊢
    exact (hn (Prod.ext rfl ((zero _ hk).trans (zero _ hl').symm))).elim

theorem Layout.binary (h : Layout D v f d) (hl : LongConstruction D) : (schedule D v f d).Binary := by
  let s := schedule D v f d
  let g : s.Port → Slot × Fin 4 := fun p => (((number (live D v f)).symm p.1).val,p.2)
  have inj : Function.Injective g := by
    intro p r he
    exact Prod.ext ((number _).symm.injective (Subtype.ext (congrArg Prod.fst he)))
      (congrArg (fun a : Slot × Fin 4 => a.2) he)
  have mem (p : s.Port) : (g p).1 ∈ live D v f := ((number (live D v f)).symm p.1).property
  have inlet (p : s.Port) : s.inlet p = (ticket (g p).1,(g p).2) :=
    Prod.ext (bill (D:=D) (v:=v) (f:=f) (d:=d) p.1) rfl
  intro u p r hp hr hn
  have hh {p r : s.Port} (hp : s.hits u p) (hr : s.hits u r) (hn : p ≠ r) :=
    h.shared hl (mem p) (mem r) (k:=(g p).2) (l:=(g r).2) (hp.1.trans hr.1.symm)
      (by rw [← inlet]; exact hp.2) (by rw [← inlet]; exact hr.2) (inj.ne hn)
  obtain ⟨hc,hu⟩ := hh hp hr hn
  have hc' := (hh hr hp hn.symm).1
  constructor
  · change Compatible (s.inlet p) (s.inlet r)
    rw [inlet,inlet]
    refine .inl ⟨.N,?_,?_⟩
    · exact le_trans (by norm_num [Flow.D,ratio] : Flow.D (ratio .N) ≤ 6.068) hc
    exact le_trans (by norm_num [Flow.D,ratio] : Flow.D (ratio .N)⁻¹ ≤ 6.068) hc'
  intro z hz
  exact (hu _ (mem z) (g z).2 (hz.1.trans hp.1.symm)).imp (fun e => inj e) (fun e => inj e)

theorem Layout.charges [DecidableEq V] (h : Layout D v f d) (hl : LongConstruction D) :
    Nonempty ((schedule D v f d).Charges (doubleSeed paid paid)) :=
  (h.binary hl).charges (bills _ _ _ _)

theorem start [DecidableEq V] (hl : LongConstruction D) (q : Qualified D) (ht : t ∈ D.blocks)
    (a : Pair) (hi : Inside D t a.1) :
    let v := axes t a
    ∃ (f : Split V) (d : Map4 V), Layout D v f d ∧ SeedOK D v f ∧
      (schedule D v f d).Reads D (fun k => Ball.ends v ((first D v f).tag k)) ∧
      (schedule D v f d).Fresh ∧ (schedule D v f d).Avoids v f ∧
      Nonempty ((schedule D v f d).Charges (doubleSeed paid paid)) := by
  obtain ⟨f,hf⟩ := core hl q ht a hi
  obtain ⟨d,hd⟩ := hf.layout hl q
  exact ⟨f,d,hd,hf.seed hl,hd.legal.reads,hd.fresh hl,hd.avoids hl,hd.charges hl⟩

end CFMP7.Flow.DoubleStep
