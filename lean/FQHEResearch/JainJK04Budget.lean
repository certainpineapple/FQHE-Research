import FQHEResearch.JainJK04MultipletLift

open scoped BigOperators
namespace FQHEResearch.JainJK04Budget
open JainA06 JainJK04Reduced JainJK04ReducedRank JainJK04SignedRank

theorem reducedAt_label {p : ℕ} (hp : 1≤p) (M : ℕ) (t : ℂ) (i : Index p) :
    ((reducedAt hp M t i).k,(reducedAt hp M t i).dir.m)=requiredBlock p i := by
  rcases i with i|i
  · rfl
  · fin_cases i <;> rfl

theorem reducedAt_distinct_labels {p : ℕ} (hp : 1≤p) (M : ℕ) (t : ℂ) :
    Function.Injective (fun i : Index p=>((reducedAt hp M t i).k,(reducedAt hp M t i).dir.m)) := by
  intro i j h
  change ((reducedAt hp M t i).k,(reducedAt hp M t i).dir.m)=
      ((reducedAt hp M t j).k,(reducedAt hp M t j).dir.m) at h
  exact requiredBlock_injective p ((reducedAt_label hp M t i).symm.trans
    (h.trans (reducedAt_label hp M t j)))

/-- Every entry of the short list contributes at most one
multiplicity rank, no magnetic count factor. Together with
disjoint labels this gives the required uniform upper budget. -/
theorem reducedAt_rank_budget (r : ℕ) (hr : 0<r) (M : ℕ) (t : ℂ) :
    (∑ i : Index (2*r),
      Module.finrank ℂ (LinearMap.range
        ((multipletOperator (reducedAt (by omega : 1≤2*r) M t i).dir).comp
          (physicalPeak (2*r) (reducedAt (by omega : 1≤2*r) M t i).k M
            (reducedAt (by omega : 1≤2*r) M t i).dir.m).subtype))) ≤ r+3 := by
  calc
    _≤∑ _ : Index (2*r),(1:ℕ) := Finset.sum_le_sum (fun i _=>multiplet_peak_rank_le _ _ _)
    _=r+3:=by simp [reducedAt_count r hr]

end FQHEResearch.JainJK04Budget
