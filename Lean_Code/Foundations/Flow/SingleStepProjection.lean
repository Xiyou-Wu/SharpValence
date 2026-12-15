import Lean_Code.Foundations.Flow.WaveLayout

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics

variable {V : Type} {D : Ball.Complex V} {core : Set V} {originV first second : V}

def Joined (rel : V → V → Prop) (core : Set V) :=
  ∀ (mark : V → Prop), (∀ ⦃src dst⦄, src ∈ core → dst ∈ core → rel src dst → mark src → mark dst) →
    ∀ ⦃src⦄, src ∈ core → mark src → ∀ ⦃dst⦄, dst ∈ core → mark dst

def Close (D : Ball.Complex V) (first second : V) := first = second ∨ Edge D first second

theorem Close.rev (near : Close D first second) : Close D second first :=
  near.imp Eq.symm Edge.flip

def Tight (D : Ball.Complex V) (core : Set V) :=
  ∀ ⦃outsideV first second pivot⦄, outsideV ∉ core → first ∈ core → second ∈ core → pivot ∈ core →
    Edge D outsideV first → Edge D outsideV second → Edge D pivot first → Edge D pivot second →
    Close D first second

structure Heights (D : Ball.Complex V) (originV : V) (height : V → ℕ) : Prop where
  base : height originV = 0
  positive : ∀ ⦃src dst⦄, Edge D src dst → src ≠ originV → 0 < height src
  near : ∀ ⦃src dst⦄, Edge D src dst → height dst ≤ height src + 1
  one : ∀ ⦃src dst⦄, Edge D src dst → height src = 1 → Edge D originV src
  lower : ∀ ⦃src dst mid⦄, Edge D src mid → Edge D dst mid →
    height src < height mid → height dst < height mid → Close D src dst
  together : ∀ ⦃src dst⦄, Edge D src dst → height src = height dst →
    ∃ mid, Edge D mid src ∧ Edge D mid dst ∧ height mid < height src

theorem heights (hl : LongConstruction D) (used : Used D originV) : ∃ height, Heights D originV height := by
  obtain ⟨place,chart⟩ := section_at (from_long hl) hl.shell used
  have localD : Local D := from_long hl
  have labelAt {src : V} {level : ℕ} {node : Node V level}
      (hs : Used D src) (he : place src = ⟨level,node⟩) : val node = src := by
    have eq := chart.mark _ hs
    rw [he] at eq
    exact eq
  have zero {node : Node V 0} (live : node ∈ Live D originV 0) : val node = originV := by
    rw [Live] at live
    exact (show node = (show Node V 0 from originV) from live) ▸ rfl
  refine ⟨fun src => (place src).1,by rw [chart.root]; rfl,?_,?_,?_,?_,?_⟩
  · intro src dst adj ne
    have live := (chart.hop adj).flip.alive
    cases he : place src with
    | mk level node =>
      cases level with
      | succ => exact Nat.zero_lt_succ _
      | zero =>
        rw [he] at live
        exact (ne ((labelAt adj.used he).symm.trans (zero live))).elim
  · intro src dst adj
    have hh := chart.hop adj
    generalize place src = sp, place dst = dp at hh ⊢
    cases hh <;> simp <;> omega
  · intro src dst adj he
    have live := (chart.hop adj).flip.alive
    cases eq : place src with
    | mk level node =>
      rw [eq] at he live
      change level = 1 at he
      subst level
      exact labelAt adj.used eq ▸ root_edge localD live
  · intro src dst mid left right llt rlt
    have lhs := chart.hop left
    have rhs := chart.hop right
    have lc := chart.mark _ left.used
    have rc := chart.mark _ right.used
    generalize place src = sp, place dst = dp, place mid = mp at lhs rhs lc rc llt rlt ⊢
    rw [← lc,← rc]
    cases lhs with
    | @up level sn mn _ live lprev =>
      cases rhs with
      | @up _ dn _ _ _ rprev =>
        by_cases same : sn = dn
        · subst dn; exact .inl rfl
        exact .inr ((localD.coherent originV level).near live lprev rprev same).1.edge
      | _ => simp at rlt
    | _ => simp at llt
  · intro src dst adj equal
    have hh := chart.hop adj
    have lc := chart.mark _ adj.used
    have rc := chart.mark _ adj.flip.used
    generalize hs : place src = sp, place dst = dp at hh lc rc equal ⊢
    cases hh with
    | up | down => simp at equal
    | @across level sn dn live _ peer =>
      cases level with
      | zero => simp [Peer] at peer
      | succ level =>
        obtain ⟨parent,pa,_,tri⟩ := peerExists peer
        have hop : Hop D originV ⟨level+1,sn⟩ ⟨level,parent⟩ :=
          .down (localD.coherent _ _ live pa).1 live pa
        change val sn = src at lc
        change val dn = dst at rc
        rw [lc,rc] at tri
        have left := front tri
        have right := front (edge_symm tri)
        have hp := chart.hop left.flip
        rw [hs] at hp
        have he := hp.unique localD hop (chart.mark _ left.used)
        exact ⟨_,left,right,by rw [he]; exact Nat.lt_succ_self _⟩

variable {height : V → ℕ}

inductive Climb (D : Ball.Complex V) (core : Set V) (height : V → ℕ) (first : V) : V → Prop
  | start {src} (mem : src ∈ core) (near : Close D first src) (low : height src = 1) :
      Climb D core height first src
  | up {src dst} (old : Climb D core height first src) (mem : dst ∈ core)
      (adj : Edge D src dst) (lt : height src < height dst) : Climb D core height first dst

theorem Climb.mem (path : Climb D core height first second) : second ∈ core := by
  cases path <;> assumption

theorem Climb.move (levels : Heights D originV height) (tight : Tight D core) (out : originV ∉ core)
    (start : first ∈ core) (base : Edge D originV first) (path : Climb D core height first second) :
    ∀ ⦃dst⦄, dst ∈ core → Edge D second dst → Climb D core height first dst := by
  induction path with
  | @start src member near low =>
    intro dst inside adj
    by_cases lt : height src < height dst
    · exact .up (.start member near low) inside adj lt
    have pos := levels.positive adj.flip (show dst ≠ originV from fun he => out (he ▸ inside))
    have eq : height dst = 1 := by omega
    apply Climb.start inside _ eq
    rcases near with he|he
    · exact .inr (he ▸ adj)
    exact tight out start inside member base (levels.one adj.flip eq) he.flip adj
  | @up src mid old member edge lt ih =>
    intro dst inside adj
    have via {prev} (mem : prev ∈ core) (ep : Edge D prev mid) (lp : height prev < height mid) :
        Climb D core height first prev := by
      rcases levels.lower edge ep lt lp with he|he
      · exact he ▸ old
      exact ih mem he
    rcases lt_trichotomy (height mid) (height dst) with less|same|more
    · exact .up (.up old member edge lt) inside adj less
    · obtain ⟨prev,ep,ed,lp⟩ := levels.together adj same
      by_cases mem : prev ∈ core
      · exact .up (via mem ep lp) inside ed (lp.trans_eq same)
      have sd : Edge D src dst := by
        rcases levels.lower edge ep lt lp with he|he
        · exact (mem (he ▸ old.mem)).elim
        rcases tight mem old.mem inside member he.flip ed edge.flip adj with he'|he'
        · subst dst; omega
        exact he'
      exact .up old inside sd (lt.trans_eq same)
    exact via inside adj.flip more

theorem Heights.low (levels : Heights D originV height) (adj : Edge D originV first) :
    height first = 1 := by
  have := levels.near adj
  have := levels.positive adj.flip adj.1.symm
  have := levels.base
  omega

theorem projected (hl : LongConstruction D) (connected : Joined (Edge D) core)
    (tight : Tight D core) (out : originV ∉ core) (ha : first ∈ core) (hb : second ∈ core)
    (ra : Edge D originV first) (rb : Edge D originV second) : Close D first second := by
  obtain ⟨height,levels⟩ := heights hl ra.used
  have path := connected (Climb D core height first)
    (fun {_ _} _ mem adj old => old.move levels tight out ha ra mem adj)
    ha (.start ha (.inl rfl) (levels.low ra)) hb
  cases path with
  | start _ near _ => exact near
  | @up src _ old _ adj lt =>
    have := levels.positive adj (show src ≠ originV from fun he => out (he ▸ old.mem))
    have := levels.low rb
    omega

theorem shared_old (hl : LongConstruction D) (connected : Joined (Edge D) core)
    (tight : Tight D core) {other : V} (out : originV ∉ core) (out' : other ∉ core)
    (ha : first ∈ core) (hb : second ∈ core) (ra : Edge D originV first)
    (sb : Edge D other second) (rs : Edge D originV other) :
    ∃ pivot ∈ core, Edge D originV pivot ∧ Edge D other pivot := by
  obtain ⟨height,levels⟩ := heights hl ra.used
  have path := connected (Climb D core height first)
    (fun {_ _} _ mem adj old => old.move levels tight out ha ra mem adj)
    ha (.start ha (.inl rfl) (levels.low ra)) hb
  cases path with
  | start _ _ low => exact ⟨_,hb,levels.one sb.flip low,sb⟩
  | @up src _ old _ adj lt =>
    have := levels.positive adj (show src ≠ originV from fun he => out (he ▸ old.mem))
    have := levels.low rs
    have := levels.near sb
    have ne : other ≠ src := fun he => out' (he ▸ old.mem)
    exact ⟨_,old.mem,levels.one adj (by omega),(levels.lower sb adj (by omega) lt).resolve_left ne⟩

end CFMP7.Flow.Wave
