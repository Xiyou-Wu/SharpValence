import Lean_Code.Proofs.Quant.Track
import Lean_Code.Foundations.Combinatorics.PortBoundaryTips

/-! R2 §5. Order the full sequence from the designated left old face to
the right one. This may reverse the order used by the underlying collar. -/
noncomputable section
namespace CFMPA.Cover.Lane
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Physical
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux : Stage Q}
  (s : Stage.Rise prev aux) (r : Ray prev.ball)

def axis := (s.full _ _ ⟨_,outer_embed s.inc (r.faces false)⟩).choose

theorem pair : s.layer.PairAt (s.inc r.c) (s.inc r.d) (axis s r) :=
  (s.full _ _ ⟨_,outer_embed s.inc (r.faces false)⟩).choose_spec

theorem corner (b : Bool) : s.inc (r.endAt b) = s.layer.a (axis s r) ∨
    s.inc (r.endAt b) = s.layer.b (axis s r) := by
  cases b
  · exact (pair s r).imp And.left And.left
  exact Or.symm ((pair s r).imp And.right And.right)

theorem same {r t : Ray prev.ball} (eq : axis s r = axis s t) : r.edge = t.edge := by
  have H (p : Ray prev.ball) :
      s.inc '' p.edge = {s.layer.a (axis s p),s.layer.b (axis s p)} := by
    simp only [Ray.edge,Set.image_insert_eq,Set.image_singleton]
    rcases pair s p with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    rw [a,b,Set.pair_comm]
  apply Set.image_injective.mpr s.inc.injective
  rw [H,H,eq]

theorem size : (s.layer.L (axis s r)).length = s.layer.degree (axis s r) -
    (valence prev.ball r.c r.d + 3) := by
  have h := pair s r
  unfold PairAt at h
  rw [s.left,s.right] at h
  simp only [s.inc.injective.eq_iff] at h
  rw [s.size]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [←a,←b]
  rw [←a,←b,Collar.reverse (x := r.c)]

def tip (b : Bool) := (s.layer.port_face_cover s.full (outer_embed s.inc (r.faces b))).choose

theorem base (b : Bool) : s.layer.r.base (tip s r b) =
    {s.inc r.c, s.inc r.d, s.inc (r.side b)} :=
  (s.layer.port_face_cover s.full (outer_embed s.inc (r.faces b))).choose_spec.1

theorem tri_eq {r t : Ray prev.ball} {u v : Bool} :
    r.tri u = t.tri v ↔ tip s r u = tip s t v := by
  have h (r : Ray prev.ball) (b : Bool) : s.inc '' r.tri b = s.layer.r.base (tip s r b) := by
    simp [Ray.tri,base,Set.image_insert_eq]
  rw [← (Set.image_injective.mpr s.inc.injective).eq_iff,h,h]
  exact ⟨fun e => s.layer.r.once _ _ e.subset,congrArg _⟩

theorem tips : (tip s r false = s.layer.g (axis s r) ∧ tip s r true = s.layer.f (axis s r)) ∨
    (tip s r false = s.layer.f (axis s r) ∧ tip s r true = s.layer.g (axis s r)) := by
  have cases' (b : Bool) : tip s r b = s.layer.g (axis s r) ∨
      tip s r b = s.layer.f (axis s r) := by
    have H : s.layer.r.base (tip s r b) =
        {s.layer.a (axis s r),s.layer.b (axis s r),s.inc (r.side b)} := by
      rw [base]
      rcases pair s r with ⟨e,f⟩|⟨e,f⟩
      · rw [e,f]
      rw [e,f,Set.insert_comm]
    obtain ⟨z,hz,hb⟩ := s.layer.r.other (s.layer.p (axis s r)).left.1.1
      (show s.layer.a (axis s r) ∈ s.layer.r.base (tip s r b) from by simp [H]) (by simp [H])
    rcases (s.layer.p (axis s r)).ends hz with rfl|rfl
    · exact .inr (s.layer.r.once _ _ (hb.trans (s.layer.left _).symm).subset)
    exact .inl (s.layer.r.once _ _ (hb.trans (s.layer.right _).symm).subset)
  have ne : tip s r false ≠ tip s r true := by
    intro he
    have eq := (tri_eq s).mpr he
    have hm : r.side false ∈ r.tri true := eq ▸ (show r.side false ∈ r.tri false from by simp [Ray.tri])
    have hc := (r.faces false).1.2.1.symm
    have hd := (r.faces false).1.2.2.1.symm
    simp [Ray.tri,hc,hd,r.inj.eq_iff] at hm
  rcases cases' false with h|h <;> rcases cases' true with e|e <;> grind

def row := if tip s r false = s.layer.g (axis s r) then s.layer.portChain (axis s r)
  else (s.layer.portChain (axis s r)).reverse

theorem layout : ∃ mid, row s r = s.layer.r.d (tip s r false) ::
    (mid ++ [s.layer.r.d (tip s r true)]) ∧ mid.length = (s.layer.L (axis s r)).length := by
  unfold row
  split
  next h =>
    obtain ⟨g,f⟩ := (tips s r).resolve_right (fun k =>
      s.layer.r.distinct (s.layer.p _) (s.layer.left _) (s.layer.right _) (k.1.symm.trans h))
    exact ⟨_,by rw [g,f,portChain],rfl⟩
  next h =>
    obtain ⟨f,g⟩ := (tips s r).resolve_left (fun k => h k.1)
    exact ⟨_,by rw [f,g,s.layer.port_reverse],List.length_reverse⟩

theorem simple : (row s r).Nodup := by
  unfold row
  split <;> simpa using s.layer.port_simple (axis s r)

def top := (s.layer.L (axis s r)).length + 1

theorem len : (row s r).length = top s r + 1 := by
  obtain ⟨m,he,hl⟩ := layout s r
  simp [he,hl,top]

theorem enough : r.last ≤ top s r := by
  unfold top Ray.last
  rw [size]
  have := s.layer.high (axis s r)
  omega

variable {V : Type}
def atOr (l : List V) (x : V) (i : ℕ) := l[i]?.getD x
theorem val {l : List V} {x : V} {i : ℕ} (h : i < l.length) :
    atOr l x i = l[i] := by simp [atOr,List.getElem?_eq_getElem h]

def pt := atOr (row s r) (s.inc r.c)
theorem first : pt s r 0 = s.layer.r.d (tip s r false) := by
  obtain ⟨m,he,_⟩ := layout s r
  simp [pt,atOr,he]
theorem last : pt s r (top s r) = s.layer.r.d (tip s r true) := by
  obtain ⟨m,he,hl⟩ := layout s r
  simp [pt,atOr,he,top,←hl]

theorem point {i : ℕ} (hi : i ≤ top s r) : pt s r i ∈ s.layer.portChain (axis s r) := by
  have h : i < (row s r).length := by rw [len];omega
  have a : pt s r i ∈ row s r := by rw [pt,val h]; exact List.getElem_mem h
  unfold row at a
  split at a <;> simpa using a

theorem inj {i j : ℕ} (hi : i ≤ top s r) (hj : j ≤ top s r)
    (he : pt s r i = pt s r j) : i = j := by
  have h := len s r
  rw [pt,val (show i < (row s r).length by omega),val (show j < (row s r).length by omega)] at he
  exact (simple s r).getElem_inj_iff.mp he

theorem next {i : ℕ} (hi : i < top s r) :
    PortAdj (s.layer.portChain (axis s r)) (pt s r i) (pt s r (i+1)) := by
  suffices H : PortAdj (row s r) (pt s r i) (pt s r (i+1)) by
    unfold row at H
    split at H
    · exact H
    exact PortAdj.reverse_iff.mp H
  have h := len s r
  have a : i < (row s r).length := by omega
  have b : i+1 < (row s r).length := by omega
  rw [pt,val a,val b]
  left
  refine List.IsInfix.trans ?_ (List.drop_suffix i (row s r)).isInfix
  rw [List.drop_eq_getElem_cons a,List.drop_eq_getElem_cons b]
  exact List.IsPrefix.isInfix (by simp only [List.cons_prefix_cons,List.nil_prefix,and_self])

end CFMPA.Cover.Lane
