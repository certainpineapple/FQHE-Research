import FQHEResearch.JainA07Containment

/-! Paper I, §19, Eq. (107). Compare the two actual Hamiltonians
at N=4, flux six, p=2 and unit coupling for every term. The two-body
sum of the reduced model is empty and the five/six subsets are absent. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA02PhysicalH0 JainA01OriginalHamiltonian JainA06

abbrev State := H 3 6
abbrev Subset4 := Finset (Fin 4)

noncomputable def allH : State →ₗ[ℂ] State := originalH 2 (fun _ => 1) 1

noncomputable def redH : State →ₗ[ℂ] State :=
  hamiltonian (reduced (p:=2) (by decide) 6) (fun _ => 1)

noncomputable def orderThree : Direction 2 6 :=
  singleColumn 6 (p:=2) (by decide) (by decide) (by decide)

noncomputable def allPart (S : Subset4) : State →ₗ[ℂ] State :=
  if 2 ≤ S.card ∧ S.card ≤ 5 then lowProjector S (cutoff 2 S.card) else 0

noncomputable def redPart (S : Subset4) : State →ₗ[ℂ] State :=
  onSubset orderThree S + onSubset orderTen S

theorem allH_sum (x : State) : allH x = ∑ S, allPart S x := by
  have h (S : Subset4) : QAt 2 S x = 0 := by
    have hc : S.card ≤ 4 := by simpa using Finset.card_le_univ S
    rw [QAt,dif_neg (by omega),LinearMap.zero_apply]
  simp only [allH,originalH,H0,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    h,Complex.ofReal_one,one_smul,Finset.sum_const_zero,add_zero]
  rw [activeClusters,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  unfold allPart
  split <;> rfl

theorem redH_sum (x : State) : redH x = ∑ S, redPart S x := by
  unfold redH hamiltonian
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Complex.ofReal_one,one_smul]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Fintype.sum_sum_type]
  have h0 : IsEmpty (PairIndex 2) := inferInstanceAs (IsEmpty (Fin 0))
  simp only [Finset.univ_eq_empty (α:=PairIndex 2),Finset.sum_empty,zero_add,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  let q₅ := singleColumn 6 (p:=2) (k:=4) (by decide) (by decide) (by decide)
  change onSubset orderThree S x + (onSubset orderTen S x +
    (onSubset q₅ S x + onSubset (sixDirection 2 6) S x)) = _
  rw [satisfies_absent q₅ x (by decide) S,
    satisfies_absent (sixDirection 2 6) x (by decide) S,add_zero,add_zero]
  rfl

theorem allPart_square (S : Subset4) (x : State) :
    (@inner ℂ _ _ x (allPart S x)).re = ‖allPart S x‖^2 := by
  unfold allPart
  split
  · exact lowProjector_expectation _ _ _
  · simp

theorem comparison (S : Subset4) (x : State) :
    (@inner ℂ _ _ x (allPart S x)).re =
      ‖allPart S x - redPart S x‖^2 + (@inner ℂ _ _ x (redPart S x)).re := by
  rw [allPart_square,redPart,LinearMap.add_apply]
  by_cases h : S.card = 3
  · have hz : onSubset orderTen S x = 0 := by
      rw [onSubset,dif_neg (by omega),LinearMap.zero_apply]
    rw [hz,add_zero,subset_positive,allPart,if_pos (by omega),h]
    exact selected_square _ _ h (show (3:ℕ) < 5 by decide) _
  by_cases h' : S.card = 4
  · have hz : onSubset orderThree S x = 0 := by
      rw [onSubset,dif_neg (by omega),LinearMap.zero_apply]
    rw [hz,zero_add,subset_positive,allPart,if_pos (by omega),h']
    exact selected_square _ _ h' (show (10:ℕ) < 12 by decide) _
  have h₃ : onSubset orderThree S x = 0 := by rw [onSubset,dif_neg h]; rfl
  have h₄ : onSubset orderTen S x = 0 := by rw [onSubset,dif_neg h']; rfl
  simp [h₃,h₄]

end FQHEResearch.JainA07