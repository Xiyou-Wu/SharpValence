import Lean_Code.Proofs.Cover.Layers
import Lean_Code.Foundations.Combinatorics.PortBoundaryTips
import Lean_Code.Foundations.Combinatorics.RecenterTransfer
import Lean_Code.Proofs.Family.ObserverLayer

/-! R2 §4. Split any directed rim edge at an apex in the next collar.
Every such apex is a new vertex of the common lifted component. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMPA.Cover.Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src dst : Stage Q}

theorem rim_step (s : Generation src dst) {x y : src.V} (h : rim src.ball x y) :
    ∃ (w : dst.V) (u : dst.Cell), w ∉ Set.range s.inc ∧
      s.inc x ∈ Set.range u.val ∧ w ∈ Set.range u.val ∧ s.inc y ∈ Set.range u.val ∧
      rim dst.ball (s.inc x) w ∧ rim dst.ball w (s.inc y) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨side,eq,_⟩ := s.layer.port_face_cover s.full (outer_embed s.inc hz)
  let w := s.layer.r.d side
  have fresh : w ∉ Set.range s.inc := by
    rintro ⟨v,hv⟩
    exact s.layer.r.fresh side ((Expansion.used_iff s.inc).mpr ⟨v,src.used v,hv⟩)
  obtain ⟨u,hu,he⟩ := s.done.has side
  have h1 : s.inc x ∈ s.layer.r.base side := by rw [eq];simp
  have h2 : s.inc y ∈ s.layer.r.base side := by rw [eq];simp
  exact ⟨w,⟨u,hu⟩,fresh,he.symm ▸ (s.layer.r.mem_cap _ _).mpr (.inl h1),
    he.symm ▸ (s.layer.r.mem_cap _ _).mpr (.inr rfl),
    he.symm ▸ (s.layer.r.mem_cap _ _).mpr (.inl h2),
    (s.layer.tip_price s.full s.done h1).1,
    SeedStar.rim_flip (s.layer.tip_price s.full s.done h2).1⟩

theorem seed_rim {x y : src.V} (root : src.Cell)
    {a b : src.V} (star : SeedStar.Single src.ball a b)
    (support : Set.range root.val = {a,b,x,y}) (ne : x ≠ y) : rim src.ball x y := by
  have hc : contains root.val x y := by simp [contains,support]
  have h := SeedStar.unique_valence root.property hc (fun _ => star.opposite root.property support)
  exact (SeedStar.front_of_count src.long ne (by decide) (by decide) h).1

theorem stable {V : Type} (F : ℕ → Set V) (hf : Monotone F) {D : Set V} (hd : D.Finite) :
    ∃ N, ∀ m ≥ N, ∀ x ∈ F (m+1), x ∉ F m → x ∉ D := by
  classical
  have E (x : V) : ∀ᶠ m in Filter.atTop, x ∈ F (m+1) → x ∈ F m := by
    by_cases h : ∃ k, x ∈ F k
    · obtain ⟨k,hk⟩ := h
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact fun _ => hf hm hk
    · exact Filter.Eventually.of_forall fun m hm => (h ⟨m+1,hm⟩).elim
  letI := hd.fintype
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.mpr (fun x : D => E x.val))
  exact ⟨N,fun m hm x hx hn hd' => hn (hN m hm ⟨x,hd'⟩ hx)⟩

end CFMPA.Quant.Axis.Poles
