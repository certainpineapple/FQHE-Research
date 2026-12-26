import FQHEResearch.JainElectronicBooleanFrame

open scoped BigOperators
namespace FQHEResearch.JainElectronicCountRegroup
open FQHEResearch.JainElectronicSignedCounts

theorem count_le {q : ℕ} (f : Fin q → Bool) : count f≤q := by
  unfold count trueSet
  calc
    _ ≤ (Finset.univ : Finset (Fin q)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = q := by simp

def countVector {n q : ℕ} (u : Fin n → Fin q → Bool) : Fin n → Fin (q+1) :=
  fun i => ⟨count (u i),Nat.lt_succ_of_le (count_le (u i))⟩

noncomputable def signedCountWeight (q : ℕ) (k : Fin (q+1)) : ℝ :=
  ∑ f : Fin q → Bool,if count f=k.val then boolSign f else 0

/-- For an arbitrary function of local residual counts, aggregate
the exact global finite signed Boolean matrix sum into independent
signed counts. The function need not factorize, so this includes
the full neighboring determinant product and both endpoint factors. -/
theorem global_count_regroup (n q : ℕ) (H : (Fin n → Fin (q+1)) → ℝ) :
    (∑ u : Fin n → Fin q → Bool,(∏ j,boolSign (u j))*H (countVector u)) =
      ∑ k : Fin n → Fin (q+1),(∏ j,signedCountWeight q (k j))*H k := by
  classical
  have he (u : Fin n → Fin q → Bool) :
      (∏ j,boolSign (u j))*H (countVector u)=
        ∑ k : Fin n → Fin (q+1),
          (∏ j,if count (u j)=(k j).val then boolSign (u j) else 0)*H k := by
    rw [Finset.sum_eq_single (countVector u)]
    · simp [countVector]
    · intro k _ hk
      have hn : ¬ ∀ j,count (u j)=(k j).val := by
        intro h
        apply hk
        funext j
        exact Fin.ext (h j).symm
      obtain ⟨j,hj⟩ := not_forall.mp hn
      have hz : (∏ i,if count (u i)=(k i).val then boolSign (u i) else 0)=0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hz,zero_mul]
    · simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul]
  congr 1
  unfold signedCountWeight
  exact (Fintype.prod_sum (fun j (f : Fin q → Bool) =>
    if count f=(k j).val then boolSign f else 0)).symm

theorem signedCountWeight_zero (q : ℕ) :
    signedCountWeight q 0=1 := signedCount_zero q

theorem signedCountWeight_one (q : ℕ) (hq : 0<q) :
    signedCountWeight q ⟨1,by omega⟩=-(q : ℝ) := signedCount_one q

end FQHEResearch.JainElectronicCountRegroup
