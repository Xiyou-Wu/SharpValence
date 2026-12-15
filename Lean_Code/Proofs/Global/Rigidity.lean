import Lean_Code.Proofs.Global.Angle

/-! Local inverse by two cosine laws, adapted from phase8/dev/CFMP8/Rigidity.lean.
The source rows are aligned with CFMP7.Slot.perm by a finite kernel check. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Gram CFMP7.Cell Real Set

private theorem cosh_strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : cosh x < cosh y := by
  have he : 1 ≤ exp x := by simpa using Real.exp_le_exp.mpr hx
  have he' : exp x < exp y := Real.exp_lt_exp.mpr hxy
  have hp : 1 < exp x * exp y := by nlinarith
  rw [cosh_eq, cosh_eq, Real.exp_neg, Real.exp_neg]
  field_simp
  nlinarith [mul_pos (sub_pos.mpr he') (sub_pos.mpr hp)]


def law (a b c : ℝ) : ℝ :=
  (a*b+c) / √((1-a^2)*(1-b^2))

theorem law_scaled (a b c : ℝ) {d e f : ℝ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    law (a / √(d*e)) (b / √(d*f)) (c / √(e*f)) =
      (a*b+d*c) / √((d*e-a^2)*(d*f-b^2)) := by
  have numeq : a / √(d*e) * (b / √(d*f)) + c / √(e*f) =
      (a*b+d*c) / (d*√(e*f)) := by
    rw [div_mul_div_comm, ← sqrt_mul (by positivity),
      show d*e*(d*f) = d^2*(e*f) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hd.le]
    field_simp
  have deneq : √((1-(a / √(d*e))^2)*(1-(b / √(d*f))^2)) =
      √((d*e-a^2)*(d*f-b^2)) / (d*√(e*f)) := by
    rw [div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    rw [show (1-a^2/(d*e))*(1-b^2/(d*f)) =
        ((d*e-a^2)*(d*f-b^2))/(d^2*(e*f)) by field_simp]
    rw [Real.sqrt_div' _ (by positivity), sqrt_mul (sq_nonneg _), sqrt_sq hd.le]
  unfold law
  rw [numeq,deneq,div_div_div_cancel_right₀ (by positivity)]

theorem law_side {a b d : ℝ} (ha : 1 < a) (hb : 1 < b) (hd : 1 < d) :
    law ((a*b+d)/√((a^2-1)*(b^2-1))) ((a*d+b)/√((a^2-1)*(d^2-1)))
       ((b*d+a)/√((b^2-1)*(d^2-1))) = a := by
  have hx := face_pos ha.le hb.le hd.le
  rw [law_scaled _ _ _ (by nlinarith : 0 < a^2-1) (by nlinarith : 0 < b^2-1)
    (by nlinarith : 0 < d^2-1)]
  rw [show (a*b+d)*(a*d+b)+(a^2-1)*(b*d+a)=a*face a b d by unfold face; ring,
    show (a^2-1)*(b^2-1)-(a*b+d)^2 = -face a b d by unfold face; ring,
    show (a^2-1)*(d^2-1)-(a*d+b)^2 = -face a b d by unfold face; ring,
    neg_mul_neg, ← sq, sqrt_sq hx.le, mul_div_cancel_right₀ _ hx.ne']

theorem raw_cos {a b c d e f : ℝ} (ha : Gram.angle a b c d e f ∈ Ioo 0 π) :
    cos (Gram.angle a b c d e f) = num a b c d e f / √(face a b d * face a c e) :=
  Real.cos_arccos (Real.arccos_lt_pi.mp ha.2).le (Real.arccos_pos.mp ha.1).le

set_option maxHeartbeats 600000 in
theorem law_angle {a b c d e f : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d) (he : 1 < e) (hf : 1 < f)
    (hx : Gram.angle a b c d e f ∈ Ioo 0 π)
    (hy : Gram.angle b a c d f e ∈ Ioo 0 π)
    (hz : Gram.angle c a b e f d ∈ Ioo 0 π) :
    law (cos (Gram.angle a b c d e f)) (cos (Gram.angle b a c d f e))
      (cos (Gram.angle c a b e f d)) = (a*b+d)/√((a^2-1)*(b^2-1)) := by
  have hd' := face_pos ha.le hb.le hd.le
  have he' := face_pos ha.le hc.le he.le
  have hf' := face_pos hb.le hc.le hf.le
  have hdet : 0 < delta a b c d e f := by
    have h1 := Real.arccos_lt_pi.mp hx.2
    have h2 := Real.arccos_pos.mp hx.1
    have hq : 0 < √(face a b d * face a c e) := by positivity
    have h3 := (lt_div_iff₀ hq).mp h1
    have h4 := (div_lt_iff₀ hq).mp h2
    have hp : 0 < face a b d * face a c e - num a b c d e f ^ 2 := by
      nlinarith only [sq_sqrt (mul_pos hd' he').le,
        mul_pos (sub_pos.mpr h3) (sub_pos.mpr h4)]
    rw [gram] at hp
    exact pos_of_mul_pos_right hp (by nlinarith : 0 ≤ a^2-1)
  rw [raw_cos hx,raw_cos hy,raw_cos hz,
    show face b a d = face a b d by unfold face; ring,
    show face c a e = face a c e by unfold face; ring,
    show face c b f = face b c f by unfold face; ring,
    law_scaled _ _ _ hd' he' hf']
  have id1 : num a b c d e f * num b a c d f e + face a b d * num c a b e f d =
      (a*b+d)*delta a b c d e f := by unfold num face delta; ring
  have id2 : face a b d * face b c f - num b a c d f e ^ 2 =
      (b^2-1)*delta a b c d e f := by unfold num face delta; ring
  rw [id1, gram, id2, show (a^2-1)*delta a b c d e f * ((b^2-1)*delta a b c d e f) =
     delta a b c d e f^2*((a^2-1)*(b^2-1)) by ring,
     sqrt_mul (sq_nonneg _), sqrt_sq hdet.le, mul_comm (delta _ _ _ _ _ _),
     mul_div_mul_right _ _ hdet.ne']



private abbrev Id := Fin 6
private def row (i : Id) : Id → Id :=
  Slot.perm (Flags.pick i)

private def IsRow (i j k l m n : Id) : Prop :=
  let p := row i
  n = p 5 ∧
  ((j = p 1 ∧ k = p 2 ∧ l = p 3 ∧ m = p 4) ∨
   (j = p 2 ∧ k = p 1 ∧ l = p 4 ∧ m = p 3) ∨
   (j = p 3 ∧ k = p 4 ∧ l = p 1 ∧ m = p 2) ∨
   (j = p 4 ∧ k = p 3 ∧ l = p 2 ∧ m = p 1))

private instance (i j k l m n : Id) : Decidable (IsRow i j k l m n) := by
  unfold IsRow
  dsimp only
  infer_instance

private theorem read_row (L : Six) {i j k l m n : Id} (hr : IsRow i j k l m n) :
    Gram.angle (cosh (L i)) (cosh (L j)) (cosh (L k)) (cosh (L l)) (cosh (L m)) (cosh (L n))
      = CFMPA.Global.angle L i := by
  have eq : CFMPA.Global.angle L i =
      Gram.angle (cosh (L i)) (cosh (L (row i 1))) (cosh (L (row i 2)))
       (cosh (L (row i 3))) (cosh (L (row i 4))) (cosh (L (row i 5))) := by
    have hr : ∀ a : Id, row a 0 = a := by decide
    unfold CFMPA.Global.angle
    change Gram.angle (cosh (L (row i 0))) _ _ _ _ _ = _
    rw [hr i]
    rfl
  rw [eq]
  rcases hr with ⟨rfl,hj⟩
  rcases hj with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rfl
  · exact angle_swap_opp _ _ _ _ _ _
  · exact angle_swap_root _ _ _ _ _ _
  · exact (angle_swap_root _ _ _ _ _ _).trans (angle_swap_opp _ _ _ _ _ _)

private def Tri (i j k l m n : Id) : Prop :=
  IsRow i j k l m n ∧ IsRow j i k l n m ∧ IsRow k i j m n l

private instance (i j k l m n : Id) : Decidable (Tri i j k l m n) := by
  unfold Tri
  infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem oriented : ∀ i : Id,
    let j := row i 1
    let k := row i 2
    let l := row i 3
    let m := row i 4
    let n := row i 5
    Tri i j k l m n ∧ Tri i l m j k n ∧ Tri j l n i k m := by decide

private def link (A : Six) (i j k : Id) := law (cos (A i)) (cos (A j)) (cos (A k))

private theorem recover_link (L : Six) (hp : ∀ i, 0 < L i)
    (ht : ∀ i, CFMPA.Global.angle L i ∈ Ioo 0 π) {i j k l m n : Id} (hs : Tri i j k l m n) :
    link (CFMPA.Global.angle L) i j k =
    (cosh (L i)*cosh (L j)+cosh (L l))/√((cosh (L i)^2-1)*(cosh (L j)^2-1)) := by
  have hx (a : Id) : 1 < cosh (L a) := by simpa using cosh_strict le_rfl (hp a)
  unfold link
  rw [← read_row L hs.1, ← read_row L hs.2.1, ← read_row L hs.2.2]
  exact law_angle (hx i) (hx j) (hx k) (hx l) (hx m) (hx n)
    (by rw [read_row L hs.1]; exact ht i)
    (by rw [read_row L hs.2.1]; exact ht j)
    (by rw [read_row L hs.2.2]; exact ht k)

def recover (A : Six) (i : Fin 6) : ℝ :=
  let j := row i 1
  let k := row i 2
  let l := row i 3
  let m := row i 4
  let n := row i 5
  law (link A i j k) (link A i l m) (link A j l n)

theorem recover_block (L : Six) (hp : ∀ i, 0 < L i)
    (ht : ∀ i, CFMPA.Global.angle L i ∈ Ioo 0 π) (i : Fin 6) :
    recover (CFMPA.Global.angle L) i = cosh (L i) := by
  have hx (a : Id) : 1 < cosh (L a) := by simpa using cosh_strict le_rfl (hp a)
  have he := oriented i
  unfold recover
  dsimp only
  rw [recover_link L hp ht he.1, recover_link L hp ht he.2.1, recover_link L hp ht he.2.2]
  exact law_side (hx i) (hx _) (hx _)

theorem rigid (x y : Six) (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i)
    (ha : ∀ i, CFMPA.Global.angle x i ∈ Ioo 0 π) (hb : ∀ i, CFMPA.Global.angle y i ∈ Ioo 0 π)
    (he : CFMPA.Global.angle x = CFMPA.Global.angle y) : x = y := by
  ext i
  have hc : cosh (x i) = cosh (y i) := by
    rw [← recover_block x hp ha i, ← recover_block y hq hb i, he]
  rcases lt_trichotomy (x i) (y i) with h|h|h
  · exact False.elim ((cosh_strict (hp i).le h).ne hc)
  · exact h
  · exact False.elim ((cosh_strict (hq i).le h).ne hc.symm)

private theorem diff_law {a b c : Six → ℝ} {x : Six}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (h : 0 < (1 - (a x)^2) * (1 - (b x)^2)) :
    DifferentiableAt ℝ (fun y => law (a y) (b y) (c y)) x := by
  have hd : DifferentiableAt ℝ (fun y => (1 - (a y)^2) * (1 - (b y)^2)) x :=
    (differentiableAt_const (1 : ℝ) |>.sub (ha.pow 2)).mul
      (differentiableAt_const (1 : ℝ) |>.sub (hb.pow 2))
  simp only [law, div_eq_mul_inv]
  exact ((ha.mul hb).add hc).mul ((hd.sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne')

private theorem diff_link (A : Six) (ht : ∀ i, A i ∈ Ioo 0 π) (i j k : Id) :
    DifferentiableAt ℝ (fun x => link x i j k) A := by
  have hp (s : Id) : 0 < 1 - cos (A s)^2 := by
    rw [← Real.sin_sq]
    exact sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (ht s).1 (ht s).2)
  have hc (s : Id) : DifferentiableAt ℝ (fun x : Six => cos (x s)) A :=
    (differentiableAt_apply s A).cos
  exact diff_law (hc i) (hc j) (hc k) (mul_pos (hp i) (hp j))

private theorem link_gt_one (L : Six) (hp : ∀ i, 0 < L i)
    (ht : ∀ i, CFMPA.Global.angle L i ∈ Ioo 0 π)
    {i j k l m n : Id} (hs : Tri i j k l m n) :
    1 < link (CFMPA.Global.angle L) i j k := by
  rw [recover_link L hp ht hs]
  have hx (a : Id) : 1 < cosh (L a) := by simpa using cosh_strict le_rfl (hp a)
  have h1 := hx i
  have h2 := hx j
  have h3 := hx l
  have h4 : 0 < (cosh (L i)^2-1)*(cosh (L j)^2-1) := mul_pos (by nlinarith) (by nlinarith)
  rw [one_lt_div (sqrt_pos.mpr h4)]
  apply (Real.sqrt_lt' (by positivity)).mpr
  have hf := face_pos h1.le h2.le h3.le
  unfold face at hf
  linarith only [hf]

theorem recover_diff (L : Six) (hp : ∀ i, 0 < L i)
    (ht : ∀ i, CFMPA.Global.angle L i ∈ Ioo 0 π) :
    DifferentiableAt ℝ recover (CFMPA.Global.angle L) := by
  apply differentiableAt_pi.mpr
  intro i
  have he := oriented i
  have h1 := link_gt_one L hp ht he.1
  have h2 := link_gt_one L hp ht he.2.1
  unfold recover
  dsimp only
  apply diff_law (diff_link _ ht _ _ _) (diff_link _ ht _ _ _) (diff_link _ ht _ _ _)
  exact mul_pos_of_neg_of_neg (by nlinarith only [h1]) (by nlinarith only [h2])

end CFMPA.Global
