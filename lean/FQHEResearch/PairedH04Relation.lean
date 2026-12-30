import FQHEResearch.PairedH04Exchange

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.PairedH04
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixCoefficientFactor
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixInternalReindex
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainSlaterGroups

variable {n q : ℕ} (hn : 4 ≤ n)

theorem minor_relation (M : ℝ) (π : Fin q → Equiv.Perm (Part n)) (m : Part n → ℕ)
    (hmin : 6*q ≤ inputExponent π (seventh hn).val) (hm : m (seventh hn).val = 6*q+3) :
    let A := outputRestrictedMatrix M π m
    (6*(q:ℝ)+3) * (minor hn false A).det + (M-1-6*(q:ℝ)) * (minor hn true A).det = 0 := by
  let A := outputRestrictedMatrix M π m
  let B := minor hn false A
  let D := (minor hn true A).submatrix (switch hn) id
  let j := (seventh hn).val
  have he : (6*(q:ℝ)+3) * B.det = (M-1-6*(q:ℝ)) * D.det := by
    rw [Matrix.det_apply,Matrix.det_apply,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have hprod : (6*(q:ℝ)+3) * (∏ i, B (σ i) i) =
        (M-1-6*(q:ℝ)) * (∏ i, D (σ i) i) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => B (σ i) i) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => D (σ i) i) (Finset.mem_univ j)]
      by_cases h : σ j = boundary hn true
      · rw [h,← mul_assoc,← mul_assoc,show (6*(q:ℝ)+3) * B (boundary hn true) j =
          (M-1-6*(q:ℝ)) * D (boundary hn true) j from boundary_entry hn M π m hm]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        exact (minor_agree hn M π m _ i fun he' =>
          (Finset.ne_of_mem_erase hi) (σ.injective (he'.trans h.symm))).symm
      · have hz : B (σ j) j = 0 := seventh_entry hn M π m hmin hm _ h
        have hd : D (σ j) j = 0 := (minor_agree hn M π m _ j h).trans hz
        rw [hz,hd,zero_mul,zero_mul,mul_zero,mul_zero]
    simp only [Units.smul_def,zsmul_eq_mul]
    linear_combination ((sign σ : ℤ) : ℝ)*hprod
  have hd : D.det = -(minor hn true A).det := by
    unfold D
    rw [Matrix.det_permute,show sign (switch hn) = -1 from sign_swap (boundary_ne hn)]
    simp
  change (6*(q:ℝ)+3) * B.det + (M-1-6*(q:ℝ)) * (minor hn true A).det = 0
  rw [he,hd]
  ring

theorem scalar_formula (u : Bool) (q : ℕ) (M : ℝ) (m : Part n → ℕ) :
    spectatorScalar hn u q M m =
      ∑ b : Fin q → Equiv.Perm (Block n false),
        ((M+2)^2 * ∏ f, ((sign (b f):ℤ):ℝ)) *
        (minor hn u (outputRestrictedMatrix M (assembleFamily (fun _ => Equiv.refl _) b) m)).det := by
  classical
  unfold spectatorScalar
  rw [dif_pos (aligned hn u),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [minor_det]
  unfold frameSign outsideFunction
  ring

/-- The seventh column at the minimum fixes the ratio of the two
six-body boundary contributions, including the exchange sign. -/
theorem scalar_relation (M : ℝ) (m : Part n → ℕ) (hm : m (seventh hn).val = 6*q+3) :
    (6*(q:ℝ)+3)*spectatorScalar hn false q M m +
      (M-1-6*(q:ℝ))*spectatorScalar hn true q M m = 0 := by
  rw [scalar_formula,scalar_formula,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro b _
  have h := minor_relation hn M _ m (outside_input hn b) hm
  dsimp only at h
  linear_combination ((M+2)^2 * ∏ f, ((sign (b f):ℤ):ℝ))*h

end FQHEResearch.PairedH04
