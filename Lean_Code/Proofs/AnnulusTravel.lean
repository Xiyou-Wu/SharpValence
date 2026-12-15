import Lean_Code.Proofs.AnnulusPay

/-! R2 6.3, the two edges of every path and the two coloured edges. -/
noncomputable section
namespace CFMPA.Annulus.Flow
open CFMPA.Quant Finset Real
open scoped Classical
variable {J U I B : Type} [Fintype I] [Fintype U] [Fintype J]

def along (L : ℝ) (s : Bool) (x : ℝ) := if s then x else L-x

structure Travel (F : Flow J U I B) (L : ℝ) (h T : J → ℝ) (z : J → ℂ)
    (d t : B → ℝ) (a : B → ℂ) : Prop where
  hz : ∀ j, z j ≠ 0
  ha : ∀ v, a v ≠ 0
  hd : ∀ v, 0 ≤ d v
  hp : ∀ j, 0 < spread (h j)
  separate : ∀ i, let j := F.endpt i true; let k := F.endpt i false
                   (spread (h j)+spread (h k))^2 ≤
                     (T j-T k)^2 + (z j/z k).arg^2
  moves : ∀ s u j, 0 < F.plain s u j ∨ (∃ i k, F.apex s i = u ∧ F.endpt i k = j) →
    let v := F.loc s u
    along L s (t v) ≤ d v + 2 * (∑' w, F.incoming s u w*d w) ∧
    cylinder (T j) (z j) (t v) (a v) ≤ d v+h j+2*(∑' w, F.outgoing s u j w*d w)

variable {F : Flow J U I B} {L γ : ℝ} {h T : J → ℝ} {z : J → ℂ} {d t : B → ℝ} {a : B → ℂ}
  (H : Travel F L h T z d t a)

def direction (F : Flow J U I B) (T : J → ℝ) (z : J → ℂ) (i : I) :=
  let j := F.endpt i true
  let k := F.endpt i false
  slope (T j-T k) |(z j/z k).arg|

theorem direction_bound (F : Flow J U I B) (T : J → ℝ) (z : J → ℂ) (i : I) :
    |F.direction T z i| ≤ 1 := slope_bound _ _

include H

theorem Travel.legs (s : Bool) (u : U) (j : J)
    (live : 0 < F.plain s u j ∨ (∃ i k, F.apex s i = u ∧ F.endpt i k = j)) :
    let v := F.loc s u
    Pay d (F.enter s u) (along L s (t v)) ∧
    Pay d (F.leave s u j) (cylinder (T j) (z j) (t v) (a v) - h j) := by
  let v := F.loc s u
  obtain ⟨hl,hr⟩ := H.moves s u j live
  have P := Pay.of_sum (d := d) (f := F.incoming s u) (a := along L s (t v) - d v)
    (fun w => mul_nonneg (F.ip _ _ _) (H.hd w)) (by linarith only [hl])
  have Q := Pay.of_sum (d := d) (f := F.outgoing s u j)
    (a := cylinder (T j) (z j) (t v) (a v) - h j - d v)
    (fun w => mul_nonneg (F.op _ _ _ _) (H.hd w)) (by linarith only [hr])
  exact ⟨(P.add (Pay.point v)).change (fun _ => rfl) (by linarith),
    (Q.add (Pay.point v)).change (fun _ => rfl) (by linarith)⟩

theorem Travel.white (s : Bool) (u : U) (j : J) :
    Pay d (fun v => F.plain s u j * (F.enter s u v+F.leave s u j v))
      (F.plain s u j * (along L s (T j)-h j)) := by
  rcases (F.pos s u j).eq_or_lt with he|he
  · simp only [← he,zero_mul]; exact Pay.eventually_zero
  obtain ⟨p,q⟩ := H.legs s u j (.inl he)
  apply Pay.mul _ he.le
  apply (p.add q).change (fun _ => rfl)
  let v := F.loc s u
  have e : |T j - t v| ≤ cylinder (T j) (z j) (t v) (a v) := by
    refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
    rw [sq_abs,cylinder,sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  cases s <;> simp only [along,if_true,Bool.false_eq_true,if_false] <;> linarith

theorem Travel.perturb (hg : 0 ≤ γ) (s : Bool) (i : I) :
    let j := F.endpt i
    let u := F.loc s (F.apex s i)
    let r := F.direction T z
    (∑ k, (along L s (T (j k))+γ*spread (h (j k)))) ≤
      ∑ k, (along L s (t u)+lam γ r s k i*cylinder (T (j k)) (z (j k)) (t u) (a u)) := by
  intro j u r
  let x := T (j true) - t u
  let y := T (j false) - t u
  let Z := |(z (j true) / z (j false)).arg|
  let U₀ := |(z (j true) / a u).arg|
  let V₀ := |(z (j false) / a u).arg|
  let g := spread (h (j true)) + spread (h (j false))
  have hs : g^2 ≤ (x-y)^2+Z^2 := by
    rw [show x-y = T (j true)-T (j false) by unfold x y; ring,show Z^2 = _ from sq_abs _]
    exact H.separate i
  have ht : Z ≤ U₀+V₀ := arg_triangle' (H.hz _) (H.hz _) (H.ha _)
  have hp : 0 < g := add_pos (H.hp _) (H.hp _)
  have ex : cylinder (T (j true)) (z (j true)) (t u) (a u) = norm x U₀ := by
    simp [cylinder,norm,U₀,x]
  have ey : cylinder (T (j false)) (z (j false)) (t u) (a u) = norm y V₀ := by
    simp [cylinder,norm,V₀,y]
  have er : slope (x-y) Z = r i := by
    rw [show x-y = T (j true)-T (j false) by unfold x y; ring]; rfl
  rw [Fintype.sum_bool,Fintype.sum_bool,ex,ey]
  cases s
  · have hs' : g^2 ≤ (-x- -y)^2+Z^2 := by linarith only [hs]
    have h' := pair_projection hg (abs_nonneg _) ht hp hs'
    dsimp only at h'
    have em : slope (-x- -y) Z = -r i := by
      rw [← er,show -x- -y = -(x-y) by ring]; simp only [slope,norm,neg_sq,neg_div]
    rw [em,neg_neg,show norm (-x) U₀ = norm x U₀ by simp [norm],
      show norm (-y) V₀ = norm y V₀ by simp [norm]] at h'
    simp only [along,lam,Bool.false_eq_true,if_false,if_true]
    unfold g x y at *
    linarith only [h']
  have h' := pair_projection hg (abs_nonneg _) ht hp hs
  dsimp only at h'
  rw [er] at h'
  simp only [along,lam,Bool.true_eq_false,if_false,if_true]
  unfold g x y at *
  linarith only [h']

end CFMPA.Annulus.Flow
