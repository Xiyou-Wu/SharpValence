import Lean_Code.Proofs.Volume.Branch

/-! R2 2258–2262. Complexification by expanding the six slots of each
real multilinear coefficient in the coordinate basis. -/
noncomputable section
namespace CFMPA.Volume.Series.Disc
open CFMPA.Hessian Set Filter Topology
open scoped Classical

abbrev C6 := Fin 6 → ℂ
abbrev Form (j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => Six) ℝ

variable {j : ℕ}

def extend (A : Form j) (v : Fin j → C6) : ℂ :=
  ∑ r : Fin j → Fin 6, (∏ t, v t (r t)) * (A (fun t => Pi.single (r t) 1) : ℂ)

theorem extend_real (A : Form j) (v : Fin j → Six) :
    extend A (fun t i => (v t i : ℂ)) = (A v : ℂ) := by
  let f (t : Fin j) (i : Fin 6) : Six := v t i • (Pi.single i 1 : Six)
  have he : (fun t => ∑ i, f t i) = v := by
    ext t i
    simp [f,Finset.sum_apply,Pi.single_apply]
  have h : A v = ∑ r : Fin j → Fin 6, (∏ t, v t (r t)) * A (fun t => Pi.single (r t) 1) := by
    calc A v = A (fun t => ∑ i, f t i) := congrArg A he.symm
         _ = _ := by
           rw [A.map_sum f]
           exact Finset.sum_congr rfl fun r _ =>
             A.map_smul_univ (fun t => v t (r t)) (fun t => Pi.single (r t) 1)
  rw [h]
  simp only [extend,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]

theorem extend_scale (A : Form j) (v : Fin j → Six) (c : Fin j → ℂ) :
    extend A (fun t i => (v t i : ℂ) * c t) = (A v : ℂ) * ∏ t, c t := by
  rw [← extend_real]
  simp only [extend,Finset.sum_mul,Finset.prod_mul_distrib,mul_right_comm]

theorem extend_diag (A : Form j) : Continuous (fun x : C6 => extend A (fun _ => x)) := by
  unfold extend
  fun_prop

variable {ι : Type}

theorem extend_sum (A : Form j) (u : ι → C6) (s : Finset ι) :
    extend A (fun _ => ∑ k ∈ s, u k) =
    ∑ p ∈ Fintype.piFinset (fun _ : Fin j => s), extend A (fun i => u (p i)) := by
  unfold extend
  rw [Finset.sum_comm (s:=Fintype.piFinset (fun _ : Fin j => s))]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_apply,← Finset.sum_mul]
  rw [Finset.prod_univ_sum (fun _ : Fin j => s) (fun t i => u i (r t))]

private theorem cofinal :
    Tendsto (fun s : Finset ι => Fintype.piFinset (fun _ : Fin j => s)) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (t.biUnion fun r => Finset.univ.image r)] with s hs
  intro r hr
  apply Fintype.mem_piFinset.mpr
  intro i
  exact hs (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

theorem box_limit (A : Form j) {u : ι → C6} {x : C6} (hs : HasSum u x)
    (ht : Summable (fun p : Fin j → ι => extend A (fun i => u (p i)))) :
    HasSum (fun p : Fin j → ι => extend A (fun i => u (p i))) (extend A (fun _ => x)) := by
  have H := (extend_diag A).continuousAt.tendsto.comp hs
  have G := Tendsto.comp ht.hasSum (cofinal (ι:=ι) (j:=j))
  have eq := tendsto_nhds_unique G (show Tendsto
    (fun s : Finset ι => ∑ p ∈ Fintype.piFinset (fun _ : Fin j => s), extend A (fun i => u (p i)))
    atTop (𝓝 (extend A (fun _ => x))) from by
      convert H using 1
      ext s
      exact (extend_sum A u s).symm)
  exact eq ▸ ht.hasSum

def complexH (i : Fin 6) (x : C6) : ℂ :=
  1 - ∑' j, extend (ψ i j) (fun _ => x)

def agrees (δ : ℝ) :=
  ∀ i (x : Six), ‖x‖ ≤ δ → complexH i (fun k => (x k : ℂ)) = (H i x : ℂ)

theorem agrees_of_hasSum {δ : ℝ}
    (h : ∀ i (x : Six), ‖x‖ ≤ δ → HasSum (fun j => ψ i j (fun _ => x)) (1-H i x)) :
    agrees δ := by
  intro i x hx
  have he := Complex.hasSum_ofReal.mpr (h i x hx)
  have he' (j : ℕ) := extend_real (ψ i j) (fun _ => x)
  unfold complexH
  simp_rw [he']
  rw [he.tsum_eq,Complex.ofReal_sub,Complex.ofReal_one]
  ring

def deg (n : ℕ × ℕ) := 1+(n.1+n.2)
def part (p : Words) := ∑ t, deg (p.2 t)

theorem complex_sum (i : Fin 6) (u : ℕ × ℕ → Six)
    (hu : Summable (fun p : Words => ‖ψ i p.1 (fun t => u (p.2 t))‖))
    {z : ℂ} (hz : ‖z‖ ≤ 1) {x : C6}
    (hx : HasSum (fun n => fun k => (u n k : ℂ) * z^deg n) x) :
    HasSum (fun p : Words => (ψ i p.1 (fun t => u (p.2 t)) : ℂ) * z^part p)
      (1-complexH i x) ∧
    Summable (fun j => ‖extend (ψ i j) (fun _ => x)‖) := by
  let f := fun p : Words => (ψ i p.1 (fun t => u (p.2 t)) : ℂ) * z^part p
  have hs : Summable f := by
    refine Summable.of_norm_bounded hu fun p => ?_
    unfold f
    rw [norm_mul,Complex.norm_real,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have H (j) : HasSum (fun p : Fin j → ℕ × ℕ => f ⟨j,p⟩) (extend (ψ i j) (fun _ => x)) := by
    have e : (fun p : Fin j → ℕ × ℕ => f ⟨j,p⟩) = (fun p : Fin j → ℕ × ℕ =>
        extend (ψ i j) (fun t k => (u (p t) k : ℂ) * z^deg (p t))) := by
      funext p
      rw [extend_scale (ψ i j) (fun t => u (p t)) (fun t => z^deg (p t)),Finset.prod_pow_eq_pow_sum]
      rfl
    rw [e]
    have hf : Summable (fun p : Fin j → ℕ × ℕ => f ⟨j,p⟩) := hs.sigma_factor j
    rw [e] at hf
    exact box_limit (ι:=ℕ × ℕ) (u:=fun n k => (u n k : ℂ) * z^deg n) (x:=x) (ψ i j) hx hf
  have ht := hs.hasSum.sigma H
  refine ⟨?_,ht.summable.norm⟩
  rw [complexH,sub_sub_cancel,ht.tsum_eq]
  exact hs.hasSum

end CFMPA.Volume.Series.Disc

