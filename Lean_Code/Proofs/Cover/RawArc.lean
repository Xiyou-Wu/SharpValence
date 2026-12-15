import Lean_Code.Proofs.Cover.RawSetup

/-! R2 §4. Representatives in the actual finite truncation disks,
and paths to the shortened edges in those same disks. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} (w : Tower Q)

open CFMP7.Winding
variable {w} {n : V → V4} {J : Type} {t : J → Tile n} {q : w.names ≃ V}
    {e : w.body ≃ₜ wallRegion n} {B : ℝ} {a b u v : V} {m l : ℕ}


def onDisk (w : Tower Q) (q : w.names ≃ V) (m : ℕ) (u : V) (z : w.body) :=
  z.val ∈ front (w.stage m) (q.symm u).val

def Reps (w : Tower Q) (q : w.names ≃ V) (m : ℕ) (R : V → w.body) :=
  ∀ u ∈ (w.labeling q).level m, w.onDisk q m u (R u)

theorem disk_reps (w : Tower Q) (q : w.names ≃ V) (m : ℕ) : ∃ R, w.Reps q m R := by
  letI := simply_connected w.series
  have H (u : V) : ∃ z, u ∈ (w.labeling q).level m → w.onDisk q m u z := by
    by_cases h : u ∈ (w.labeling q).level m
    · obtain ⟨x,rfl⟩ := (w.labeling q).mem.mp h
      obtain ⟨y,z,⟨ne,_,_,b,hb,⟨⟨i,hi⟩,⟨j,hj⟩⟩,_⟩,_⟩ := (w.stage m).ok.2.1 x
      have hh := foot_mem (S := support (w.stage m) b) (v := (w.stage m).code x)
        (w := (w.stage m).code y) ⟨i,congrArg (w.stage m).code hi⟩
        ⟨j,congrArg (w.stage m).code hj⟩ ((w.stage m).code.injective.ne ne)
      refine ⟨⟨_,mem_iUnion.mpr ⟨m,b,hb,hh.1⟩⟩,fun _ => ?_⟩
      change _ ∈ front _ (q.symm (q (w.name m x))).val
      rw [q.symm_apply_apply]
      exact ⟨⟨b,hb,hh.1⟩,hh.2⟩
    exact ⟨Classical.ofNonempty,fun he => (h he).elim⟩
  exact Classical.skolem.mp H

theorem onDisk.join {x y : w.body} (hx : w.onDisk q m u x) (hy : w.onDisk q m u y) :
    ∃ γ : Path x y, ∀ i, w.onDisk q m u (γ i) := by
  obtain ⟨f,hf⟩ := front_joined _ _ hx hy
  let g (i : I) : w.body := ⟨f i,mem_iUnion.mpr ⟨m,(hf i).1⟩⟩
  exact ⟨⟨⟨g,f.continuous.subtype_mk _⟩,Subtype.ext f.source,Subtype.ext f.target⟩,hf⟩

theorem Raw.ends (hr : (w.labeling q).atRim m u v) {f} (h : w.Raw q u v f) :
    w.onDisk q m u (f 0) ∧ w.onDisk q m v (f 1) := by
  obtain ⟨b,hb⟩ := piece_of_edge hr
  have he (i) : (f i).val ∈ solid (w.stage m) :=
    ⟨_,b.property,(h.runs i).1,fun j hj => hb ((h.runs i).2 j hj)⟩
  exact ⟨⟨he _,h.first⟩,⟨he _,h.last⟩⟩

def observed (e : w.body ≃ₜ wallRegion n) (p : Poles n a b) (hn : WallNormals n) (o : H)
    (z : w.body) := p.view o (align e p hn z)

def tip (e : w.body ≃ₜ wallRegion n) (p : Poles n a b) (hn : WallNormals n) (o : H)
    (R : V → w.body) (u : V) (outer : Bool) :=
  if outer then p.z u else observed e p hn o (R u)

inductive Stub (w : Tower Q) (q : w.names ≃ V) (e : w.body ≃ₜ wallRegion n)
    (p : Poles n a b) (hn : WallNormals n) (o : H) (m : ℕ) (R : V → w.body)
    (u : V) (z : w.body) :
    ∀ (outer : Bool), Path (tip e p hn o R u outer) (observed e p hn o z) → Prop
  | plain (f : Path (R u) z) (hf : ∀ i, w.onDisk q m u (f i))
      (γ : Path (observed e p hn o (R u)) (observed e p hn o z))
      (h : ∀ i, γ i = observed e p hn o (f i)) :
      Stub w q e p hn o m R u z false γ
  | start (f : Path (R u) z) (hf : ∀ i, w.onDisk q m u (f i))
      (γ : Path (observed e p hn o (R u)) (observed e p hn o z))
      (h : ∀ i, γ i = observed e p hn o (f i)) :
      Stub w q e p hn o m R u z true ((Axis.chord (p.z u) _).trans γ)

variable (M : w.Mounted q e t B) (p : Poles n a b) (hn : WallNormals n) {o : H}
    (ho : p.Inside o) {R : V → w.body}

include M ho in
theorem stub_exists (hu : Off a b u) (hR : w.onDisk q m u (R u))
    {z} (hz : w.onDisk q m u z) (b : Bool) :
    ∃ γ, w.Stub q e p hn o m R u z b γ := by
  obtain ⟨f,hf⟩ := hR.join hz
  have hc : Continuous (align e p hn) := (p.alignment hn).continuous.comp e.continuous.subtype_val
  obtain ⟨γ,hγ,_⟩ := p.project_arc hn hu ho (f.map hc)
    (fun i => align_wall M p hn _ (hf i).2)
  cases b
  · exact ⟨_,.plain f hf γ hγ⟩
  exact ⟨_,.start f hf γ hγ⟩

include M ho in
theorem Stub.re (hu : Off a b u) {z i γ} (st : w.Stub q e p hn o m R u z i γ) :
    ∀ j, 0 < (γ j / p.z u).re := by
  cases st with
  | plain f hf γ h =>
    exact fun j => by rw [h];exact p.wall_re hn hu ho (align_wall M p hn _ (hf j).2)
  | start f hf γ h =>
    have H (j) : γ j ∈ Metric.ball (p.z u) (p.radius u) := by
      rw [h];exact p.wall_disk hn hu ho (align_wall M p hn _ (hf j).2)
    exact fun j => p.ball_re hn hu (p.complete_in_disk hn γ H j)

end CFMPA.Quant.Physical.Tower

