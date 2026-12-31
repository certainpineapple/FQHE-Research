import FQHEResearch.PairedH03BlueRow

/-! Two active rows. Subtract the unique forbidden two-cycle. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {i j : I}

theorem crossed_sum (z : R) (x : I → R) (B : Finset I) (hj : j ∈ U)
    (hne : i ≠ j) :
    ∑ p ∈ (arrows {i,j} U).filter (fun p => p i = j), blueTerm z x U B {i,j} p =
      (∑ l ∈ (U.erase j).erase i, blueRow z x U B j l) * blueRow z x U B i j := by
  let S := (arrows {i,j} U).filter (fun p => p i = j)
  have h (p) (hp : p ∈ S) : p j ∈ (U.erase j).erase i := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,_⟩ := (arrows_iff.mp hp).1 j (by simp)
    have h₃ := ((arrows_iff.mp hp).1 i (by simp)).2.2
    rw [hg] at h₃
    exact mem_erase.mpr ⟨h₃,mem_erase.mpr ⟨h₂,h₁⟩⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun p : I → I => p j) h,sum_mul]
  apply sum_congr rfl
  intro l hl
  obtain ⟨hl,hu⟩ := mem_erase.mp hl
  have hf : S.filter (fun p => p j = l) =
      ((arrows {j,i} U).filter (fun p => p j = l)).filter (fun p => p i = j) := by
    rw [pair_comm j i]
    ext p
    simp [S,and_assoc,and_left_comm,and_comm]
  rw [hf,sum_filter,pair_comm i j,fix_arrow (by simp [hne.symm]) (by simp [hl])
    (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm]
  simp only [Function.update_of_ne hne,update_term (show j ∉ ({i} : Finset I) by simp [hne.symm]),
    ← mul_ite_zero,← mul_sum]
  congr 1
  rw [← sum_filter]
  change (∑ p ∈ (arrows (insert i ∅) U).filter (fun p => p i = j),
    blueTerm z x U B (insert i ∅) p) = _
  rw [blue_fixed _ _ _ (by simp) (by simp) (mem_erase.mpr ⟨hne.symm,hj⟩),blue_empty,mul_one]

theorem blue_two (z : R) (x : I → R) (B : Finset I) (hj : j ∈ U)
    (hne : i ≠ j) :
    blue z x U B {i,j} =
      (∑ l ∈ (U.erase i).erase j, blueRow z x U B i l) *
        (∑ l ∈ U.erase j, blueRow z x U B j l) +
      (∑ l ∈ (U.erase j).erase i, blueRow z x U B j l) * blueRow z x U B i j := by
  change blue z x U B (insert i {j}) = _
  rw [blue_sum _ _ _ _ i,← sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm,hj⟩),
    crossed_sum z x B hj hne]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro l hl
  obtain ⟨hl,hu⟩ := mem_erase.mp hl
  rw [blue_fixed _ _ _ (by simp [hne]) (by simp [hl]) hu,blue_single]

end FQHEResearch.PairedH03.Graph
