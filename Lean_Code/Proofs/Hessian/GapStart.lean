import Lean_Code.Proofs.Hessian.Spokes

/-! If there is at least one unused radial edge then the penultimate
and last selected spokes do not share an outer face. -/
noncomputable section
namespace CFMPA.Quant.Physical.Belt
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open scoped Classical

variable {V : Type} [Fintype V] {D : Ball.Complex V} {a b : V} {d : ℕ}

theorem build_gap (r : Belt D a b d) (ok : Qualified D) (long : LongConstruction D)
    (star : SeedStar.Single D a b) (hd : 7 < d) :
    ∃ f : Begin D, f.ang.side false = a ∧ f.ang.side true = b ∧
      f.ang.c = r.p 1 ∧ f.ang.d = r.p 0 ∧
      ∀ s u v, (f.radial s 5).tri u ≠ (f.radial s 6).tri v := by
  obtain ⟨f,ha,hb,hc,he,h₁,h₂,h₃⟩ := r.build_precise ok long star
  refine ⟨f,ha,hb,hc,he,?_⟩
  intro s u v h
  simp only [Ray.tri,h₁,h₂,h₃] at h
  have hh := (r.same_tri (pick_lt r.large 5) (nb_lt r.large 5 u)
    (pick_lt r.large 6) (nb_lt r.large 6 v) h).2.1
  cases v <;> norm_num [pick,nb,nxt,prev,show 1 ≠ d by omega] at hh
  omega

end CFMPA.Quant.Physical.Belt
