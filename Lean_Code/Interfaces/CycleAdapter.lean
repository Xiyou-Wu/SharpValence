import Lean_Code.Proofs.Quant.CycleFrame
import Lean_Code.Proofs.Cover.Projection
import Lean_Code.Proofs.Volume.RadialBase
import Lean_Code.Interfaces.DiskTower

/-! R2 §8, lines 1888–1910. The d-spoke cyclic split, placed on the
actual expanding stars over a prescribed slot of the initial gluing. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis CFMPA.LengthBudget CFMPA.Cover.Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} {D : Size}
    {fr : Frame w D} (a : fr.Placement V)

def Frame.Placement.double : Double a.flow D.val where
  hd := D.property
  e := Equiv.refl _
  w := mass D
  pole s := a.code 0 (w.start.ang.side s)
  terminal j := a.code 0 (fr.belt.p j.val)
  ti := fun i j he => Fin.ext (fr.belt.inj _ _ i.isLt j.isLt ((a.code 0).injective he))
  ne := (a.code 0).injective.ne (w.start.ang.inj.ne (by decide))
  off j := ⟨(a.code 0).injective.ne (fr.belt.off true j.val).symm,
    (a.code 0).injective.ne (fr.belt.off false j.val).symm⟩
  good s := a.good _
  init s x := mass_start D s x
  src := by
    rintro ⟨s,j⟩
    exact congrArg (a.code 0) (fr.center s j)
  dst := by
    rintro ⟨s,j⟩
    exact congrArg (a.code 0) (fr.spoke s j)

theorem Frame.Placement.fresh (l : ℕ) {z : V}
    (hz : z ∈ a.flow.G l) (u : (w.stage 0).V) : z ≠ a.code 0 u := by
  intro he
  apply (Finset.mem_sdiff.mp hz).2
  rw [he]
  exact a.mono (Nat.zero_le l) (a.mem.mpr ⟨u,rfl⟩)

theorem frame_exists (star : SeedStar.Single (w.stage 0).ball
    (w.start.ang.side false) (w.start.ang.side true)) (c : (w.stage 0).Cell) :
    ∃ D : Size, D.val = valence (w.stage 0).ball
      (w.start.ang.side false) (w.start.ang.side true) ∧ Nonempty (Frame w D) := by
  obtain ⟨b,_,_⟩ := cyclic_belt (w.stage 0).ok star.axis c.val c.property (star.cover _ c.property)
  let d : Size := ⟨_,b.large⟩
  obtain ⟨f,placed,hc,hd⟩ := start (d := d) b (w.stage 0).ok (w.stage 0).long star
  refine ⟨d,rfl,⟨b,f,placed,?_,hd⟩⟩
  intro s j
  cases s <;> exact hc _ _

variable {P : Realization.Pairing T} {B : Flags.Pairing (T × ℤˣ)}
    (seven : Seven P) (r : Relabel (Cover.Q P) (Glue.pairing B))

include seven in
theorem cyclic_seed (hf : Cover.NoFlip P) (sheet : Sheet B) (i j : Idx) (ne : i ≠ j) :
    ∃ (w : Tower B) (c : (w.stage 0).Cell) (D : Size),
      Nonempty (Frame w D) ∧ D.val = degree P (read P (((Component.mark B).label sheet).1,
        Glue.index i j)) ∧ (w.stage 0).tag c = sheet ∧
      w.start.ang.side true = vert r c i ∧ w.start.ang.side false = vert r c j := by
  let τ := r.σ ((Component.mark B).label sheet)
  obtain ⟨src,c,tag,straight,star⟩ := SeedStar.single (Cover.seven P seven) r sheet (τ.injective.ne ne.symm)
  obtain ⟨f,ha,hb,_,_⟩ := seed_begin src.ok src.long star c.val c.property
  let stage : ℕ → Stage B := Nat.rec src (fun _ x => (x.rise (high (Cover.seven P seven) r)).choose)
  let step (m) : Stage.Rise (stage m) (stage (m+1)) :=
    Classical.choice ((stage m).rise (high (Cover.seven P seven) r)).choose_spec
  let w : Tower B := ⟨stage,step,f⟩
  have va : f.ang.side false = vert r c j := by rw [vert,tet,tag,straight]; exact ha
  have vb : f.ang.side true = vert r c i := by rw [vert,tet,tag,straight]; exact hb
  have hs : SeedStar.Single src.ball (f.ang.side false) (f.ang.side true) := by rwa [ha,hb]
  obtain ⟨D,hD,fr⟩ := frame_exists (w := w) hs c
  refine ⟨w,c,D,fr,hD.trans ?_,tag,vb,va⟩
  change valence src.ball (f.ang.side false) (f.ang.side true) = _
  rw [va,vb,valence_base r hf c ne.symm (by rw [←va,←vb]; exact hs.axis),tet,tag,Glue.index_symm j i]

end CFMPA.Quant.Physical.Cycle
#print axioms CFMPA.Quant.Physical.Cycle.cyclic_seed
