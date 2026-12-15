import Lean_Code.Proofs.Quant.CycleShare

noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset Style
variable {D : Size}

structure Labeled (D : Size) (n : ℕ) : Prop where
  equal : ∀ {i j : X D n}, (p D n).same i j → style D n i = style D n j
  near : ∀ {i j : X D n} {u}, (p D n).near i j u →
    (style D n i).openEnd u = true ∧ (style D n j).openEnd (!u) = true

variable {n : ℕ}

theorem usable (x : (p D n).Ticket) : (style D n x.parent).usable x.slot := by
  obtain ⟨hl,hm⟩ := aligned D n x.parent
  refine ⟨hl ▸ x.le,?_⟩
  intro u e b h
  rw [← hl] at e
  rw [← hm] at h
  exact x.ok u e ⟨_,h⟩

theorem spawned (n : ℕ) (x : (p D n).Ticket) :
    style D (n+1) x = (style D n x.parent).spawn x.role x.slot := rfl

theorem Labeled.pass (h : Labeled D n) {x y : (p D n).Ticket} (e : (p D n).equivalent x y) :
    style D (n+1) x = style D (n+1) y := by
  rw [spawned,spawned]
  rcases e with ⟨e,hb,hs⟩|⟨hx,hy,u,v,ha,hb,rfl,_,_,hn⟩
  · rw [h.equal e,hb,hs]
  obtain ⟨l,r⟩ := h.near hn
  rw [hx,hy,ha,hb,(aligned D n x.parent).1,(aligned D n y.parent).1,Style.joined l,Style.joined r]

theorem Labeled.contact (h : Labeled D n) {x y : (p D n).Ticket} {u} (e : (p D n).neighbors x y u) :
    Style.Compatible (style D (n+1) x) (style D (n+1) y) u := by
  obtain ⟨i,j,hi,hj,⟨he,_⟩,hb,ht⟩ := e
  rw [h.pass hi,h.pass hj,spawned,spawned,h.equal he,hb]
  exact Style.adjacent (h.equal he ▸ usable i) (usable j) ht _


theorem labeled (D : Size) (n : ℕ) : Labeled D n := by
  induction n with
  | zero =>
    exact ⟨fun {_ _} _ => rfl,fun {_ _ _} _ => ⟨rfl,rfl⟩⟩
  | succ n ih =>
    refine ⟨fun {_ _} => ih.pass,fun {_ _ _} h => ?_⟩
    exact ⟨(ih.contact h).2.2.1,(ih.contact h).2.2.2.1⟩

theorem compatible {x y : X D n} {u} (h : (p D n).near x y u) :
    Style.Compatible (style D n x) (style D n y) u := by
  cases n with
  | zero => exact ⟨trivial,trivial,rfl,rfl,Or.inl rfl⟩
  | succ n => exact (labeled D n).contact h

theorem ordinary (x : X D n) : (style D n x).ordinary := by
  cases n with
  | zero => trivial
  | succ n => change (p D n).Ticket at x; rw [spawned]; exact Style.spawned _ _ _



variable {n : ℕ} {x y : (p D n).Ticket} {u : Bool}

theorem apex_style (hr : x.role = false) (hn : (p D n).near x.parent y.parent u)
    (hi : x.slot = tip ((p D n).last x.parent) u) : style D (n+1) x = Style.middle true := by
  rw [spawned,hr,hi,(aligned D n _).1]
  exact Style.joined ((labeled D n).near hn).1

theorem crossing_style (h : (p D n).crossing x y u) (e : (p D n).neighbors x y u) :
    style D (n+1) x = Style.middle true ∧ style D (n+1) y = Style.middle false := by
  have hx := apex_style (x := x) (y := y) h.1 h.2.2.1 h.2.2.2.1
  have hy := ((labeled D n).contact e).2.2.2.2
  rw [hx] at hy
  exact ⟨hx,hy.resolve_left (by decide)⟩


end CFMPA.Quant.Physical.Cycle
