import Lean_Code.Proofs.Quant.Compat

/-! R2 ch:real, type agreement even across physical gaps. -/
noncomputable section
namespace CFMPA.Quant.Physical
open scoped Classical

structure Labeled (n : ℕ) : Prop where
  equal : ∀ {i j : X n}, (p n).same i j → style n i = style n j
  near : ∀ {i j : X n} {u}, (p n).near i j u →
    (style n i).openEnd u = true ∧ (style n j).openEnd (!u) = true

variable {n : ℕ}

theorem usable (x : (p n).Ticket) : (style n x.parent).usable x.slot := by
  obtain ⟨hl,hm⟩ := aligned n x.parent
  refine ⟨hl ▸ x.le,?_⟩
  intro u e b h
  rw [← hl] at e
  rw [← hm] at h
  exact x.ok u e ⟨_,h⟩

theorem spawned (n : ℕ) (x : (p n).Ticket) :
    style (n+1) x = (style n x.parent).spawn x.role x.slot := rfl

theorem Labeled.pass (h : Labeled n) {x y : (p n).Ticket} (e : (p n).equivalent x y) :
    style (n+1) x = style (n+1) y := by
  rw [spawned,spawned]
  rcases e with ⟨e,hb,hs⟩|⟨hx,hy,u,v,ha,hb,rfl,_,_,hn⟩
  · rw [h.equal e,hb,hs]
  obtain ⟨l,r⟩ := h.near hn
  rw [hx,hy,ha,hb,(aligned n x.parent).1,(aligned n y.parent).1,Style.joined l,Style.joined r]

theorem Labeled.contact (h : Labeled n) {x y : (p n).Ticket} {u} (e : (p n).neighbors x y u) :
    Style.Compatible (style (n+1) x) (style (n+1) y) u := by
  obtain ⟨i,j,hi,hj,⟨he,_⟩,hb,ht⟩ := e
  rw [h.pass hi,h.pass hj,spawned,spawned,h.equal he,hb]
  exact Style.adjacent (h.equal he ▸ usable i) (usable j) ht _

theorem labeled (n : ℕ) : Labeled n := by
  induction n with
  | zero =>
    constructor
    · exact fun {_ _} (e : _ = _) => congrArg (style 0) e
    change ∀ {i j : Root} {u}, root.near i j u → _
    rintro (_|⟨b,i⟩) (_|⟨c,j⟩) u h <;> simp [root] at h
    change (Style.radial i).openEnd u = true ∧ (Style.radial j).openEnd (!u) = true
    cases u <;> simp [Style.openEnd,StepTo] at * <;> omega
  | succ n ih =>
    refine ⟨fun {_ _} => ih.pass,fun {_ _ _} h => ?_⟩
    exact ⟨(ih.contact h).2.2.1,(ih.contact h).2.2.2.1⟩

theorem compatible {x y : X n} {u} (hn : 0 < n) (h : (p n).near x y u) :
    Style.Compatible (style n x) (style n y) u := by
  cases n with
  | zero => omega
  | succ n => exact (labeled n).contact h

theorem ordinary (hn : 0 < n) (x : X n) : (style n x).ordinary := by
  cases n with
  | zero => omega
  | succ n => change (p n).Ticket at x; rw [spawned]; exact Style.spawned _ _ _

theorem same_direction (n) {x y : X n} (e : (p n).same x y) :
    (p n).flow x = (p n).flow y ∧ (p n).dir x = (p n).dir y :=
  ((stable n).agree e).2

end CFMPA.Quant.Physical
