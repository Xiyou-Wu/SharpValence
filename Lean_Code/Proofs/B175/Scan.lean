import Lean_Code.Proofs.B175.Tables

namespace CFMPA.B175

/-- A proof by reduction on a bounded block of indices. -/
def scan (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (start+n) && scan p start n

theorem scan_sound {p : ℕ → Bool} {start size : ℕ} (h : scan p start size = true) :
    ∀ i, start ≤ i → i < start+size → p i = true := by
  induction size with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    intro i hi hu
    by_cases e : i = start+n
    · exact e.symm ▸ h.1
    exact ih h.2 i hi (by omega)

def RangeOK (p : ℕ → Bool) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → p i = true

theorem glue {p : ℕ → Bool} {lo mid hi : ℕ}
    (a : RangeOK p lo mid) (b : RangeOK p mid hi) : RangeOK p lo hi := by
  intro i h h'
  rcases lt_or_ge i mid with k|k
  · exact a i h k
  · exact b i k h'

end CFMPA.B175
