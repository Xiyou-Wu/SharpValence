import Lean_Code.Proofs.TwoSheets
import Lean_Code.Proofs.Global.Orientable
import Lean_Code.Interfaces.Pullback

/-! R2 §§9–11. The competitors range over all finite ideal pairings
on the same topological pair. No geometric or orientability hypothesis
on a competing triangulation. -/
noncomputable section
namespace CFMPA.Complexity
open CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Oct CFMPA.Volume CFMPA.Local
open Filter Real
open scoped Classical

variable {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)
  (conn : FaceConnected P) (hn : Review.NoReturn P) (sev : Seven P)
  {L : Edge P → ℝ} (g : Geometry P L)
include conn hn sev g

theorem competitor_bound {U : Type} [Fintype U] (Q : Pairing U) (s : Same P Q) :
    physical P L ≤ Fintype.card U * v8 :=
  reduce_bound P (fun R S => orientable_bound R S) Q conn hn sev g s
    (Review.pullback_same P Q hn s)

theorem volume_bound : physical P L ≤ complexity P * v8 := by
  obtain ⟨U,inst,Q,s,he⟩ := attained P
  rw [← he]
  exact competitor_bound P conn hn sev g Q s

theorem minimal (h : Fintype.card T * v8 - physical P L < v8) :
    complexity P = Fintype.card T :=
  Volume.minimal_of_gap Density.oct_pos (upper P) (volume_bound P conn hn sev g) h

variable [Fintype (Edge P)]

theorem regular_criterion {e : Edge P} (he : ∀ k, degree P e ≤ degree P k)
    (h : Fintype.card T * (v8 - R (ell P e)) < v8) : complexity P = Fintype.card T := by
  apply minimal P conn hn sev g
  rw [mul_sub] at h
  exact lt_of_le_of_lt (sub_le_sub_left (sandwich P sev g he).1.1 _) h

theorem variance_criterion
    (h : (∑ e, (degree P e : ℝ) * (v8 - R (ell P e)))/6 -
      (∑ t, D (square P t))/300 < v8) : complexity P = Fintype.card T := by
  apply minimal P conn hn sev g
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,degree_sum] at h
  have hh := (quantitative_volume P conn sev g).1
  linarith

omit conn hn sev g in
theorem eventual_minimal {U : ℕ → Type} [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    (Q : ∀ i, Pairing (U i)) [∀ i, Fintype (Edge (Q i))]
    (c : ∀ i, FaceConnected (Q i)) (nr : ∀ i, Review.NoReturn (Q i))
    (m : ℕ → ℝ) (hd : ∀ i e, m i ≤ (degree (Q i) e : ℝ))
    (hm : Tendsto m atTop atTop)
    (hs : limsup (fun i => ENNReal.ofReal (mass (Q i))) atTop <
      ENNReal.ofReal (v8 / π^2)) :
    ∀ᶠ i in atTop, complexity (Q i) = Fintype.card (U i) := by
  let L (i : ℕ) := if h : Seven (Q i) then (CFMPA.main _ (nr i) h).choose else 0
  have h7 : ∀ᶠ i in atTop, Seven (Q i) := by
    filter_upwards [hm.eventually (eventually_ge_atTop (7:ℝ))] with i hi e
    exact_mod_cast hi.trans (hd i e)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h7
  have G (i : ℕ) : Geometry (Q (i+N)) (L (i+N)) := by
    have h := hN (i+N) (by omega)
    rw [show L (i+N) = _ from dif_pos h]
    exact (CFMPA.main _ (nr _) h).choose_spec.1
  have H := eventual_gap (fun i => Q (i+N)) (fun i => m (i+N)) (fun i => L (i+N)) G
    (fun i => hd (i+N)) (hm.comp (tendsto_add_atTop_nat N))
    (by rw [limsup_nat_add (fun i => ENNReal.ofReal (mass (Q i))) N]; exact hs)
  obtain ⟨M,hM⟩ := eventually_atTop.1 H
  filter_upwards [eventually_ge_atTop (M+N)] with j hj
  obtain ⟨i,rfl⟩ : ∃ i, j = i + N := ⟨j-N,by omega⟩
  exact minimal _ (c _) (nr _) (hN _ (by omega)) (G i) (hM i (by omega))

omit conn hn sev g in
theorem word_minimal {n : ℕ} [NeZero n] (w : Family.Word n) (h : 2 ≤ n) :
    complexity (Family.pairing w) = 3*n := by
  letI : Fintype (Edge (Family.pairing w)) := Fintype.ofEquiv Bool (Family.twoEdges w).symm
  obtain ⟨K,hK,_⟩ := Family.family_main w h
  apply Family.V_minimal h (Family.weight_le w)
  · simpa only [Family.tet_card] using upper (Family.pairing w)
  rw [← family_volume w hK]
  exact volume_bound _ (Family.face_connected w) (Family.noReturn w) (Family.seven w h) hK

end CFMPA.Complexity
