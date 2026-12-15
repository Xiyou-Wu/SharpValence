import Lean_Code.Proofs.Hessian.Window

/-! Three kinds of geodesic triangles, with a continuous join along
the vertical cut. No extra corner of the boundary is introduced by this cut. -/
noncomputable section
namespace CFMPA.HalfPlane
open Set Filter Topology Arc
private def join (b : ℝ) (g h : Arc) (x : ℝ) :=
  if x ≤ b then g.height x else h.height x

private theorem join_cont {b : ℝ} {g h : Arc} (he : g.height b = h.height b) :
    Continuous (join b g h) :=
  continuous_if_le continuous_id continuous_const g.height_cont.continuousOn
    h.height_cont.continuousOn (fun x hx => by change x = b at hx; rwa [hx])

private theorem strip_union {a b c : ℝ} {g h u v : Arc} (ha : a < b) (hb : b < c)
    (he : g.height b = h.height b) (hf : u.height b = v.height b) :
    band a b g u ∪ band b c h v = strip a c (join b g h) (join b u v) := by
  ext p
  simp only [Set.mem_union,band,mem_setOf_eq,strip,join,mem_Icc]
  by_cases hh : p.1 = b
  · rw [hh,if_pos le_rfl,if_pos le_rfl,he,hf]
    grind
  split_ifs <;> grind

private theorem distinct {g h : Arc} {a b x : ℝ}
    (hg : 0 < g.height a) (hh : 0 < g.height b) (hh' : 0 < h.height b)
    (he : g.height a = h.height a) (hn : g.height b ≠ h.height b)
    (hx : x ≠ a) (hp : 0 < g.height x) :
    g.height x ≠ h.height x := by
  intro eq
  have ht := crossed hg he hp (show 0 < h.height x by rwa [← eq])
  rw [eq,sub_self] at ht
  have hz : h.center - g.center = 0 := by
    rcases mul_eq_zero.mp ht.symm with h|h
    · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact (hx (sub_eq_zero.mp h)).elim
  have hhg := crossed hg he hh hh'
  rw [hz,mul_zero,zero_mul] at hhg
  exact hn (by nlinarith)

private theorem as_strip (a b : ℝ) (g h : Arc) :
    band a b g h = strip a b g.height h.height := by
  ext; simp [band,strip,and_assoc]

theorem Triangle.edge_regular (t : Triangle) :
    ∃ K : Set (ℝ × ℝ), K.Finite ∧ ∀ z ∈ frontier t.points, z ∉ K →
      z ∈ closure (interior t.points) ∧ ∀ U ∈ 𝓝 z, ∃ V ∈ 𝓝 z, V ⊆ U ∧
        IsPreconnected (V \ t.points) := by
  cases t with
  | left A B C e h r =>
    have hac := e.trans_lt r
    have hg : 0 < (A.link C).height C.x := by rw [A.right _ hac]; exact C.pos
    have hh : 0 < (A.link C).height A.x := by rw [A.left]; exact A.pos
    have hh' : 0 < (B.link C).height A.x := by rw [e,B.left]; exact B.pos
    rw [points,as_strip]
    apply strip_edge hac (A.link C).height_cont (B.link C).height_cont
    intro x hx
    exact distinct hg hh hh' (by rw [A.right _ hac,B.right _ r])
      (by rw [A.left,e,B.left]; exact h.ne) hx.2.ne
      (covers_of_endpoints hh hg x (Ioo_subset_Icc_self hx))
  | right A B C e h r =>
    have hac := r.trans_eq e
    have hg : 0 < (A.link B).height A.x := by rw [A.left]; exact A.pos
    have hh : 0 < (A.link B).height B.x := by rw [A.right _ r]; exact B.pos
    have hh' : 0 < (A.link C).height B.x := by rw [e,A.right _ hac]; exact C.pos
    rw [points,as_strip]
    apply strip_edge r (A.link B).height_cont (A.link C).height_cont
    intro x hx
    exact distinct hg hh hh' (by rw [A.left,A.left])
      (by rw [A.right _ r,e,A.right _ hac]; exact h.ne) hx.1.ne'
      (covers_of_endpoints hg hh x (Ioo_subset_Icc_self hx))
  | proper A B C ab bc nc =>
    have ac := ab.trans bc
    have hg : 0 < (A.link B).height A.x := by rw [A.left]; exact A.pos
    have hh : 0 < (A.link B).height B.x := by rw [A.right _ ab]; exact B.pos
    have hu : 0 < (B.link C).height B.x := by rw [B.left]; exact B.pos
    have hv : 0 < (B.link C).height C.x := by rw [B.right _ bc]; exact C.pos
    have hk : 0 < (A.link C).height B.x :=
      covers_of_endpoints (by rw [A.left]; exact A.pos)
        (by rw [A.right _ ac]; exact C.pos) B.x ⟨ab.le,bc.le⟩
    have he : (A.link B).height B.x = (B.link C).height B.x := by rw [A.right _ ab,B.left]
    have hf : (A.link C).height B.x = (A.link C).height B.x := rfl
    have hs (x) (hx : x ∈ Ioo A.x C.x) :
        join B.x (A.link B) (B.link C) x ≠ join B.x (A.link C) (A.link C) x := by
      unfold join
      split
      · next h =>
          exact distinct hg hh hk (by rw [A.left,A.left]) (by rw [A.right _ ab]; exact nc)
            hx.1.ne' (covers_of_endpoints hg hh x ⟨hx.1.le,h⟩)
      next h =>
        exact distinct hv hu hk (by rw [B.right _ bc,A.right _ ac]) (by rw [B.left]; exact nc)
          hx.2.ne (covers_of_endpoints hu hv x ⟨(not_le.mp h).le,hx.2.le⟩)
    rw [points,region]
    split
    · rw [strip_union ab bc he hf]
      exact strip_edge ac (join_cont he) (join_cont hf) hs
    rw [strip_union ab bc hf he]
    exact strip_edge ac (join_cont hf) (join_cont he) (fun x hx => (hs x hx).symm)

end CFMPA.HalfPlane
