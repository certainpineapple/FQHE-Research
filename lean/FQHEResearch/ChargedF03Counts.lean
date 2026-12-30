import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Paper III, F.1, F.3 and F.4. The symbols count states, before
identifying these numbers with dimensions of polynomial spaces. -/

namespace FQHEResearch.ManyHoles

/-- Number of particles minus one, following the sphere modules' indexing. -/
def q (s h : ℕ) := 2*s+h+3
def N (s h : ℕ) := q s h + 1
def mu (s h : ℕ) := s+h
def flux (s h p : ℕ) := p * q s h + mu s h

theorem particles (s h : ℕ) : N s h = 2*s+h+4 := rfl
theorem capacity (s h : ℕ) : 2 * mu s h + 4 = N s h + h := by
  unfold N q mu
  omega

def minCount (s h : ℕ) := (mu s h + 3).choose h
def cfCount (s h : ℕ) := (N s h + h).choose h

/-- Number of multisets of size r in s symbols, including s=r=0. -/
def symCount (s r : ℕ) := (s+r-1).choose r
def term (s h r : ℕ) := symCount s r * (N s h + h - 2*r).choose (h-r)
def count (s h : ℕ) := ∑ r ∈ Finset.range (h+1), term s h r

def threshold : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | h+3 => max (6*(h+3)-3) (2*(h+3)+3+(h+2)^2/8)

theorem term_zero (s h : ℕ) : term s h 0 = cfCount s h := by
  simp [term,symCount,cfCount]

theorem count_closed (s : ℕ) : count s 0 = 1 := by
  simp [count,term_zero,cfCount]

theorem count_no_extra (h : ℕ) : count 0 h = cfCount 0 h := by
  unfold count
  rw [Finset.sum_eq_single 0]
  · exact term_zero 0 h
  · intro r _ hr
    unfold term symCount
    rw [Nat.choose_eq_zero_of_lt (by omega : 0+r-1 < r),Nat.zero_mul]
  · simp

end FQHEResearch.ManyHoles
