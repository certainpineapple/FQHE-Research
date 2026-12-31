import FQHEResearch.JainK01Bracket
import FQHEResearch.JainK01Shell
import FQHEResearch.JainA02SingletRelative

/-! Paper II, Appendix A1. Total differentiation annihilates
the fully projected closed shell, for every positive exponent. -/

open MvPolynomial Function
namespace FQHEResearch.JainK01Translation
open FQHEResearch
open JainK01Tensor JainK01Alternant JainK01Derivative JainK01Bracket
open JainK01Shell JainK01Projection JainK01Sphere
open JainA02GlobalRaise JainA02SingletRelative JainA02RelativeIdeal JainA02PhysicalDelta
open JainA02FluxOperators JainA02PhysicalSU2

variable {N n p : ℕ}

theorem raise_delta_pow (N p : ℕ) : globalRaise (Delta N ^ p) = 0 := by
  apply globalRaise_pow_zero
  unfold Delta
  exact globalRaise_prod_zero _ _ (fun _ _ => globalRaise_diff _ _)

theorem ordered_total (R : Index N → MatrixRow) (p : ℕ) :
    total N (applyRows R (Delta N ^ p)) =
      ∑ i, applyRows (update R i (bracket (R i))) (Delta N ^ p) := by
  have h := raise_delta_pow N p
  unfold globalRaise clusterRaise vectorField at h
  simp only [pow_zero,one_mul] at h
  rw [total,LinearMap.sum_apply]
  simp_rw [partialArray_apply]
  rw [Finset.sum_add_distrib,← map_sum,h,map_zero,zero_add]

theorem updated_zero (hp : 1 ≤ p) (R : Index N → MatrixRow) (i : Index N)
    {A : MatrixRow} (h : A ∈ Submodule.span ℂ {B | ∃ j, i ≠ j ∧ B = R j}) :
    alt N p (applyRows (update R i A) (Delta N ^ p)) = 0 := by
  let T := (alt N p).compMultilinearMap (tensor (Delta N ^ p))
  change T (update R i A) = 0
  induction h using Submodule.span_induction with
  | mem B h =>
    obtain ⟨j,hij,rfl⟩ := h
    change alt N p (applyRows (update R i (R j)) (Delta N ^ p)) = 0
    rw [← slater_alt hp]
    exact duplicate_zero _ _ hij (by simp [Ne.symm hij])
  | zero => exact T.map_update_zero R i
  | add a b _ _ h g => rw [T.map_update_add,h,g,add_zero]
  | smul c a _ h => rw [T.map_update_smul,h,smul_zero]

theorem shell_total (hp : 1 ≤ p) (s : Shell N n) (M : ℕ) :
    total N (slater (shellRow M ∘ s) (Delta N ^ p)) = 0 := by
  rw [slater_alt hp,total_alt,ordered_total,map_sum]
  exact Finset.sum_eq_zero fun i _ => updated_zero hp _ i (bracket_mem s M i)

theorem wave_raise (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p) :
    raiseFlux Finset.univ (wave s p) = 0 := by
  apply Subtype.ext
  change globalRaise (wave s p).val = 0
  apply coordinates_inj N
  rw [map_zero,← total_coordinates]
  have h := shell_total hp s (flux n p)
  rw [← physical_projected s hn p,map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (scale_ne _))

end FQHEResearch.JainK01Translation
