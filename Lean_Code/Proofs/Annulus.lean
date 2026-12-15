import Lean_Code.Proofs.AnnulusProjection
import Lean_Code.Proofs.Volume.Grouped

/-! R2 Proposition prop:annulus, L1250–1493. J indexes all terminal
disks, I indexes the adjacent pairs, k = F.count, ε = μγ. The terminal
function e is 1 on C and D and zero on the other disks. We allow any
terminal function satisfying the angular displacement inequality. -/
noncomputable section
namespace CFMPA.Annulus
open CFMPA.Quant Finset Real Metric
open scoped Classical
variable {J U I B α : Type} [Fintype I] [Fintype U] [Fintype J]

theorem annulus (F : Flow J U I B)
    {q γ δ ξ κ L Ω A R M a₁ a₂ : ℝ} (hq : 0 < q) (hg : 0 ≤ γ)
    (hd : F.μ * (√(1+γ^2)-1) ≤ δ) (hx : max (2*a₁+2*δ) (2*(1+γ)*a₂) ≤ ξ)
    (hu : ξ < 1) (hk : 1 + ξ^2/(6*(1-ξ^2)) ≤ κ)
    (grp : F.Grouped a₁ a₂ R M) (hm : F.mass true = F.mass false)
    (one : ∑ j, F.mass true j = 1) (cap : ∀ j, F.rate δ j < 1)
    (ne : ∀ i, F.endpt i true ≠ F.endpt i false)
    (Z : J ⊕ α ⊕ B → ℂ) (r : J ⊕ α ⊕ B → ℝ)
    (hL : 0 < L) (hr : ∀ i, 0 < r i)
    (band : ∀ i, 1 ≤ ‖Z i‖-r i ∧ ‖Z i‖+r i ≤ exp L)
    (dis : ∀ i j, i ≠ j → Disjoint (ball (Z i) (r i)) (ball (Z j) (r j)))
    (e : J → ℝ) (b : α → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hA : ∀ s : Finset α, ∑ i ∈ s, b i ^ 2 ≤ A) :
    let h := fun j => halfWidth Z r (.inl j)
    let T := fun j => tau (Z (.inl j)) (r (.inl j))
    let z := fun j => Z (.inl j)
    let c := fun i => halfWidth Z r (.inr (.inl i))
    let d := fun v => halfWidth Z r (.inr (.inr v))
    let t := fun v => tau (Z (.inr (.inr v))) (r (.inr (.inr v)))
    let a := fun v => Z (.inr (.inr v))
    |Ω| ≤ (∑ j, e j * spread (h j)) + 2 * (∑' i, b i * spread (c i)) →
    (∀ s u j, 0 < F.plain s u j ∨ (∃ i k, F.apex s i = u ∧ F.endpt i k = j) →
      let v := F.loc s u
      Flow.along L s (t v) ≤ d v + 2*(∑' w, F.incoming s u w*d w) ∧
      cylinder (T j) (z j) (t v) (a v) ≤ d v+h j+2*(∑' w, F.outgoing s u j w*d w)) →
    q*|Ω| ≤ 2*q^2*A+κ*(4*R+γ^2*M+(Fintype.card I:ℝ)*((2*a₁+2*δ)^2-4*a₁^2))+
      ∑ j, G (F.rate δ j) (q*e j-F.gain γ j) := by
  intro h T z c d t a ang moves
  have hrad (i) : r i < ‖Z i‖ := by linarith [(band i).1]
  have hne (i) : Z i ≠ 0 := norm_pos_iff.mp ((hr i).trans (hrad i))
  have hp (i) : 0 < halfWidth Z r i := halfwidth_pos (hr i) (hrad i)
  have hh (j) : 0 ≤ h j := (hp (.inl j)).le
  have hv (v) : 0 ≤ d v := (hp (.inr (.inr v))).le
  have H : F.Travel L h T z d t a := by
    refine ⟨fun _ => hne _,fun _ => hne _,hv,?_,?_,moves⟩
    · intro j
      exact arctan_pos.mpr (sinh_pos_iff.mpr (hp _))
    intro i
    exact separation (hr _) (hr _) (hrad _) (hrad _)
      (dis (.inl (F.endpt i true)) (.inl (F.endpt i false)) (fun e => ne i (Sum.inl.inj e)))
  let w := F.w γ (F.direction T z)
  obtain ⟨hw,hR⟩ := F.grouped_sum grp hg hd hx _ (F.direction_bound T z)
  have hs : Summable (fun v => w v * d v) := by
    have Hs := ((disk_widths hL hr band dis).1).comp_injective
      (show Function.Injective (fun v : B => (Sum.inr (Sum.inr v) : J ⊕ α ⊕ B)) from
        fun _ _ he => Sum.inr.inj (Sum.inr.inj he))
    have Ht : Summable (fun v => w v ^2) := summable_of_sum_le (fun _ => sq_nonneg _) hR
    apply Summable.of_nonneg_of_le (fun v => mul_nonneg (hw v).1 (hv v)) _ (Ht.add Hs)
    intro v
    change w v * d v ≤ w v ^2 + d v ^2
    nlinarith [sq_nonneg (w v - d v)]
  have rad := H.projection_sum hg hd hh hm one hs
  have hx0 : 0 ≤ ξ := by
    have hp' : 1 ≤ √(1+γ^2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
    have hδ := (mul_nonneg F.hμ.le (sub_nonneg.mpr hp')).trans hd
    exact (add_nonneg (mul_nonneg (by norm_num) grp.nonneg)
      (mul_nonneg (by norm_num) hδ)).trans (max_le_iff.mp hx).1
  apply cost hq hx0 hu hk h (F.rate δ) (fun j => q*e j-F.gain γ j) c b d w hh
    (fun j => (cap j).le) (fun i => (hp _).le) hb hv hw hA hR
  · intro s u
    let V := (univ : Finset J).disjSum (s.disjSum u)
    have hpack := CFMP7.Annulus.plane_packing (S := V) hL (fun i _ => hr i)
      (fun i _ => band i) (fun i _ j _ => dis i j)
    have eq := CFMP7.Annulus.total_of_disk_integrals (S := V)
      (fun i _ => ⟨(hr i).le,hrad i⟩) (fun i _ => rfl) hpack
    unfold V at eq
    rw [sum_disjSum,sum_disjSum] at eq
    exact eq
  have he : (∑ j, (F.rate δ j*h j + (q*e j-F.gain γ j)*spread (h j))) =
      (∑ j, (F.rate δ j*h j - F.gain γ j*spread (h j))) + q*(∑ j, e j*spread (h j)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left ang hq.le,rad]

end CFMPA.Annulus
