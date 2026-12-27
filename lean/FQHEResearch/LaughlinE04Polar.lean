import FQHEResearch.LaughlinE04Rank
import FQHEResearch.LaughlinE04Trace

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

variable {N m r ℓ a S : ℕ}

/-- The complex reduced density block at north orbital sum S. The southern
orbitals are numbered from the opposite pole and all are traced over. -/
def polarDensity (N m ℓ a S : ℕ) :=
  reduced a (N-a) m (ℓ-1) (m*(N-1)-ℓ) S

lemma polar_parameters (hr : 2 ≤ r) (hm : m = 2*r-1)
    (hl : 2 ≤ ℓ) (hh : ℓ ≤ N-1) (ha : a ≤ N) :
    Polar a (N-a) m r (ℓ-1) (m*(N-1)-ℓ) := by
  have hf : N-1 ≤ m*(N-1) := Nat.le_mul_of_pos_left _ (by omega)
  have he : a + (N-a) = N := Nat.add_sub_of_le ha
  constructor
  · omega
  · exact hr
  · rw [he]
    omega
  · omega
  · omega

/-- E04. The rectangle has a rows and ℓ−1−r(a−1) columns. Test the
sign of the width before natural subtraction, including at d=0. -/
theorem polar_rank (hr : 2 ≤ r) (hm : m = 2*r-1)
    (hl : 2 ≤ ℓ) (hh : ℓ ≤ N-1) (ha : 0 < a) (haN : a ≤ N) (d : ℕ) :
    (polarDensity N m ℓ a (m*a.choose 2+d)).rank =
      if r*(a-1) ≤ ℓ-1 then Fintype.card (Rect a (ℓ-1-r*(a-1)) d) else 0 := by
  have h := polar_parameters hr hm hl hh haN
  have hf := h.flux
  rw [polarDensity, reduced_rank]
  split_ifs with hu
  · exact spectral_rank h ha (Nat.sub_add_cancel hu).symm (by omega) (by omega) d
  · rw [spectral_zero h ha (lt_of_not_ge hu), Matrix.rank_zero]

theorem negative_width_rank (hr : 2 ≤ r) (hm : m = 2*r-1)
    (hl : 2 ≤ ℓ) (hh : ℓ ≤ N-1) (ha : a ≤ N) (hu : ℓ-1 < r*(a-1)) (S : ℕ) :
    (polarDensity N m ℓ a S).rank = 0 := by
  by_cases hs : S < m*a.choose 2
  · rw [polarDensity, reduced, density_rank, below_root hs, Matrix.rank_zero]
  have ha' : 0 < a := by
    by_contra! h
    have he : a = 0 := by omega
    simp [he] at hu
  rw [← Nat.add_sub_of_le (le_of_not_gt hs), polar_rank hr hm hl hh ha' ha,
      if_neg (not_le_of_lt hu)]

theorem below_root_rank (hs : S < m*a.choose 2) (N ℓ : ℕ) :
    (polarDensity N m ℓ a S).rank = 0 := by
  rw [polarDensity, reduced, density_rank, below_root hs, Matrix.rank_zero]

/-- E04 vacuum. The south cutoff still retains the constant multiple of Δ^m. -/
theorem vacuum_rank (hr : 2 ≤ r) (hm : m = 2*r-1)
    (hl : 2 ≤ ℓ) (hh : ℓ ≤ N-1) :
    (polarDensity N m ℓ 0 0).rank = 1 := by
  have h := polar_parameters hr hm hl hh (Nat.zero_le N)
  have hf := h.flux
  have H := reduced_rank 0 (N-0) m (ℓ-1) (m*(N-1)-ℓ) 0
  have H' := H.trans (root_rank h.odd (by simp) h.vacuum (by omega) (by omega))
  simpa [polarDensity] using H'

theorem vacuum_positive_sum (N m ℓ : ℕ) (hS : 0 < S) :
    (polarDensity N m ℓ 0 S).rank = 0 := by
  have he : orbital 0 (N-0) m (ℓ-1) (m*(N-1)-ℓ) S = 0 := by
    ext I J
    have h := I.property.2.2
    simp at h
    omega
  rw [polarDensity, reduced, density_rank, he, Matrix.rank_zero]

end FQHEResearch.LaughlinE04
