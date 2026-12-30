import FQHEResearch.LaughlinE03Total
import FQHEResearch.LaughlinE01Singular

/-! Counting in occupation coordinates and for the normalized orbital
entanglement spectrum. The normalization may factor in any nonzero way. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin

variable {N s a b A B : ℕ} {d : ℤ}

theorem occupation_rank_eq (e : Layout N a b) (hc : A+B = flux 3 N+1) (d : ℤ) :
    (occupationBlock e 3 A B d).rank =
      min (count a (width 3 a A) d) (count b (width 3 b B) d) := by
  rw [occupation_rank e hc, block_rank_eq e hc]

theorem amplitudes_rank_eq (e : Layout N a b) (hc : A+B = flux 3 N+1)
    {u : Occupation 3 a A d → ℂ} {v : Occupation 3 b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (amplitudes e u v).rank = min (count a (width 3 a A) d) (count b (width 3 b B) d) := by
  rw [amplitudes_rank e hc hu hv, block_rank_eq e hc]

theorem density_rank_eq (e : Layout N a b) (hc : A+B = flux 3 N+1)
    {u : Occupation 3 a A d → ℂ} {v : Occupation 3 b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (density e u v).rank = min (count a (width 3 a A) d) (count b (width 3 b B) d) := by
  rw [density_rank e hc hu hv, block_rank_eq e hc]

theorem singular_count_eq (e : Layout N a b) (hc : A+B = flux 3 N+1)
    {u : Occupation 3 a A d → ℂ} {v : Occupation 3 b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    singularCount (amplitudes e u v) =
      min (count a (width 3 a A) d) (count b (width 3 b B) d) := by
  rw [singularCount_eq_rank, amplitudes_rank_eq e hc hu hv]

theorem total_singular_count (hs : s+1 = a+b) (e : Layout (s+1) a b)
    (u : ∀ d, Occupation 3 a (s+a) d → ℂ) (v : ∀ d, Occupation 3 b (s+b) d → ℂ)
    (hu : ∀ d i, u d i ≠ 0) (hv : ∀ d j, v d j ≠ 0) :
    ∑ d ∈ Finset.Icc 0 ((a : ℤ)*b), singularCount (amplitudes e (u d) (v d)) =
      (a+b).choose a := by
  rw [← total_rank hs e]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [singularCount_eq_rank, amplitudes_rank e (matched_cut hs) (hu d) (hv d)]

end FQHEResearch.LaughlinE03