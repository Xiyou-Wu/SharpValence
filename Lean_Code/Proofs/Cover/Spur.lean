import Lean_Code.Proofs.Cover.Lane

/-! Child rays on all ports of a full lane. Only an inward direction
is prescribed at a tip; the other side is forced by the outer sphere. -/
noncomputable section
namespace CFMPA.Cover.Lane
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Physical
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux : Stage Q}
  (s : Stage.Rise prev aux) (r : Ray prev.ball)


theorem gap : 2 ≤ r.last := by
  have := r.short
  unfold Ray.last
  omega

theorem private_at {i : ℕ} (a : 0 < i) (b : i < top s r) :
    pt s r i ∈ s.layer.L (axis s r) := by
  have ne : pt s r i ≠ s.layer.r.d (tip s r false) ∧
      pt s r i ≠ s.layer.r.d (tip s r true) := by
    rw [← first,← last]
    exact ⟨fun h => a.ne' (inj s r b.le (Nat.zero_le _) h),
      fun h => b.ne (inj s r b.le le_rfl h)⟩
  have H := s.layer.port_mem.mp (point s r b.le)
  rcases tips s r with ⟨g,f⟩|⟨g,f⟩ <;> rw [g,f] at ne <;> tauto

theorem face_at {i : ℕ} (hi : i ≤ top s r) :
    face aux.ball (s.inc r.c) (s.inc r.d) (pt s r i) := by
  have H : face aux.ball (s.layer.a (axis s r)) (s.layer.b (axis s r)) (pt s r i) := by
    rcases s.layer.port_mem.mp (point s r hi) with h|h|p
    · rw [h];exact s.layer.tip_face s.done (s.layer.right _)
    · rw [h];exact s.layer.tip_face s.done (s.layer.left _)
    exact s.layer.private_face s.done p
  rcases pair s r with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact H
  obtain ⟨ab,ac,bc,t,ht,hc,hz⟩ := H
  exact ⟨ab.symm,bc,ac,t,ht,And.symm hc,hz⟩

theorem price_at (b : Bool) {i : ℕ} (hi : i ≤ top s r) :
    valence aux.ball (s.inc (r.endAt b)) (pt s r i) =
      if i = 0 ∨ i = top s r then 3 else 2 := by
  have tipPrice (u : Bool) :
      valence aux.ball (s.inc (r.endAt b)) (s.layer.r.d (tip s r u)) = 3 := by
    apply (s.layer.tip_price s.full s.done _).2
    cases b <;> simp [base,Ray.endAt]
  split
  next h =>
    rcases h with rfl|rfl
    · rw [first];exact tipPrice _
    rw [last];exact tipPrice _
  next h => exact (s.layer.private_price s.done
    (private_at s r (by omega) (by omega)) (corner s r b)).2

include s in
theorem attach {x y z : aux.V} (cost : valence aux.ball x y ≤ 3) (face : outer aux.ball x y z)
    (u : Bool) : ∃ t : Ray aux.ball, t.c = x ∧ t.d = y ∧ t.side u = z := by
  obtain ⟨a,b,n,⟨p⟩⟩ := s.done.long.shell.path x y ⟨_,face⟩
  obtain ⟨w,ne,hw⟩ : ∃ w, z ≠ w ∧ outer aux.ball x y w := by
    rcases p.ends face with rfl|rfl
    · exact ⟨_,p.apart,p.right⟩
    exact ⟨_,p.apart.symm,p.left⟩
  let f (v : Bool) := if v = u then z else w
  have inj : Function.Injective f := by
    intro i j h
    cases i <;> cases j <;> cases u <;> simp [f,ne,ne.symm] at *
  have faces (v) : outer aux.ball x y (f v) := by unfold f;split <;> assumption
  have cover (q) (h : outer aux.ball x y q) : ∃ v, f v = q := by
    rcases (s.layer.port_two_faces s.done face hw ne q).mp h with rfl|rfl
    · exact ⟨u,by simp [f]⟩
    exact ⟨!u,by simp [f]⟩
  exact ⟨⟨x,y,f,inj,faces,cover,cost⟩,rfl,rfl,by simp [f]⟩

theorem make (b : Bool) (i : ℕ) (hi : i ≤ top s r) :
    ∃ t : Ray aux.ball, t.c = s.inc (r.endAt b) ∧ t.d = pt s r i ∧
      (0 < i → t.side false = pt s r (i-1)) ∧ (i < top s r → t.side true = pt s r (i+1)) := by
  have cost : valence aux.ball (s.inc (r.endAt b)) (pt s r i) ≤ 3 := by
    rw [price_at s r b hi]
    split <;> decide
  have hnext (j) (hj : j < top s r) :
      outer aux.ball (s.inc (r.endAt b)) (pt s r j) (pt s r (j+1)) :=
    s.layer.port_outer s.done (corner s r b) (next s r hj)
  have := enough s r
  have := gap r
  cases i with
  | zero =>
    obtain ⟨t,a,d,h⟩ := attach s cost (hnext 0 (by omega)) true
    exact ⟨t,a,d,by omega,fun _ => h⟩
  | succ i =>
    obtain ⟨t,a,d,h⟩ := attach s cost (s.layer.port_outer s.done (corner s r b)
        (next s r (show i < top s r by omega)).symm) false
    refine ⟨t,a,d,fun _ => h,fun hh => ?_⟩
    obtain ⟨v,hv⟩ := t.all _ (by rw [a,d];exact hnext _ hh)
    cases v
    · have he := inj s r (show i ≤ top s r by omega) (show i+1+1 ≤ top s r by omega)
        (h.symm.trans hv)
      omega
    exact hv

def spur (b : Bool) (i : ℕ) : Ray aux.ball :=
  (make s r b (min i (top s r)) (min_le_right ..)).choose

theorem spur_spec (b : Bool) {i : ℕ} (hi : i ≤ top s r) :
    (spur s r b i).c = s.inc (r.endAt b) ∧ (spur s r b i).d = pt s r i ∧
    (0 < i → (spur s r b i).side false = pt s r (i-1)) ∧
    (i < top s r → (spur s r b i).side true = pt s r (i+1)) := by
  have H := (make s r b (min i (top s r)) (min_le_right ..)).choose_spec
  change (spur s r b i).c = _ ∧ (spur s r b i).d = _ ∧ (0 < min i (top s r) → (spur s r b i).side false = _) ∧ (min i (top s r) < top s r → (spur s r b i).side true = _) at H
  rwa [min_eq_left hi] at H


theorem third (b u : Bool) {i : ℕ} (hi : i ≤ top s r) :
    outer aux.ball (s.inc (r.endAt b)) (pt s r i) ((spur s r b i).side u) := by
  have H := (spur s r b i).faces u
  rwa [(spur_spec s r b hi).1,(spur_spec s r b hi).2.1] at H

theorem side_port (b u : Bool) {i : ℕ} (hi : i ≤ top s r) :
    ∃ k, PortAdj (s.layer.portChain k) (pt s r i) ((spur s r b i).side u) := by
  obtain ⟨k,_,edge⟩ := s.layer.outer_port s.full s.done
    (s.layer.port_endpoint (corner s r b)) (third s r b u hi)
  exact ⟨_,edge⟩

theorem side_new (b u : Bool) {i : ℕ} (hi : i ≤ top s r) :
    (spur s r b i).side u ∉ Set.range s.inc := by
  obtain ⟨_,e⟩ := side_port s r b u hi
  exact fun h => s.layer.port_new e.right (s.old.mpr h)

end CFMPA.Cover.Lane
