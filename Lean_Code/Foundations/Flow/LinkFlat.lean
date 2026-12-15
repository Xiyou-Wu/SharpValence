import Lean_Code.Foundations.Flow.LinkTriangle

namespace CFMP7.Flow.Curvature
variable {V : Type} {R S : V → V → Prop} {T U : V → V → V → Prop}
  {f : V → V → V → ℤ} {a b z : V}

def Flat (R : V → V → Prop) (T : V → V → V → Prop) :=
  ∀ f : V → V → V → ℤ, Gauge f → (∀ i j k, T i j k → f i j k ≤ 1) → SimpleBound R f

theorem Flat.empty (h : ∀ i j, ¬R i j) : Flat R T := by
  intro _ _ _ a b _ _ t
  exact (h a b t.first).elim

theorem Flat.mono (h : Flat R T) (sub : ∀ i j, S i j → R i j)
    (keep : ∀ i j k, T i j k → U i j k) : Flat S U := by
  intro f hf ht
  apply (h f hf (fun i j k t => ht i j k (keep i j k t))).extend
  intro a b l u t _ _ ne
  exact (ne (sub a b t.first)).elim

def Join (R : V → V → Prop) (a b : V) (x y : V) : Prop :=
  R x y ∨ x = a ∧ y = b ∨ x = b ∧ y = a

theorem Flat.leaf (h : Flat R T) (ab : a ≠ b)
    (ha : ∀ i, ¬ R a i ∧ ¬ R i a) : Flat (Join R a b) T := by
  intro f hf ht
  apply (h f hf ht).extend
  intro i j l u t nd ne nj
  have he := t.first
  rcases he.resolve_left nj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨p,q,m,w,rfl,s,rfl,_,_,hb⟩ := t.strip nd ne ab
    by_cases hm : m = []
    · subst m
      obtain ⟨rfl,rfl,rfl⟩ := s.empty
      simp [hf.zero]
    have eq : p = j := by simpa [Join,(ha p).2,ab] using s.last
    exact (hb (eq ▸ (s.ends hm).2)).elim
  obtain ⟨p,q,m,w,rfl,s,rfl,_,ha',_⟩ := t.strip nd ne ab.symm
  by_cases hm : m = []
  · subst m
    obtain ⟨rfl,rfl,rfl⟩ := s.empty
    simp [hf.zero]
  have eq : q = i := by simpa [Join,(ha q).1,ab] using s.first
  exact (ha' (eq ▸ (s.ends hm).1)).elim

def raised [DecidableEq V] (f : V → V → V → ℤ) (z : V) (d : V → ℤ) (i j k : V) :=
  if i = z then max (f i j k) |d j-d k| else f i j k

theorem Gauge.raise [DecidableEq V] (h : Gauge f) (z : V) (d : V → ℤ) :
    Gauge (raised f z d) := by
  constructor
  · intro i j
    simp [raised,h.zero]
  intro i j k l
  unfold raised
  split
  · apply max_le
    · exact (h.tri _ _ k _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    exact (abs_sub_le (d j) (d k) (d l)).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  exact h.tri _ _ _ _

theorem Flat.triangle (h : Flat R T)
    (edges : ∀ i j, S i j → Join R a b i j)
    (keep : ∀ i j k, T i j k → U i j k)
    (tip : ∀ f, (∀ i j k, U i j k → f i j k ≤ (1:ℤ)) → Tip f a b z)
    (az : a ≠ z) (zb : z ≠ b) (ab : a ≠ b)
    (h1 : R a z) (h2 : R z b) (h3 : R b z) (h4 : R z a)
    (d : V → ℤ) (hd : ∀ i j, T z i j → |d i-d j| ≤ 1)
    (big : 5 ≤ |d a-d b|) : Flat S U := by
  classical
  intro f hf ht
  have h0 := h f hf (fun i j k t => ht i j k (keep i j k t))
  have hg (i j k) : f i j k ≤ raised f z d i j k := by
    unfold raised
    split
    · exact le_max_left _ _
    exact le_rfl
  have hr := h _ (hf.raise z d) (by
    intro i j k t
    have hu := ht i j k (keep i j k t)
    unfold raised
    split
    next he => subst i; exact max_le hu (hd _ _ t)
    exact hu)
  apply h0.extend
  intro i j l u t nd ne nj
  rcases (edges _ _ t.first).resolve_left nj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Curvature.triangle hf h0 t nd ne edges az zb ab h1 h2 (tip _ ht) hg
      (by simp only [raised,if_pos rfl]; exact big.trans (le_max_right _ _)) hr
  have back (x y) (hs : S x y) : Join R i j x y := by
    simpa [Join,or_comm,or_left_comm,or_assoc] using edges _ _ hs
  exact Curvature.triangle hf h0 t nd ne back zb.symm az.symm ab.symm h3 h4 (tip _ ht).swap hg
      (by simp only [raised,if_pos rfl,abs_sub_comm (d i) (d j)]; exact big.trans (le_max_right _ _)) hr

end CFMP7.Flow.Curvature
