import FQHEResearch.ChargedB03Scalar
import Mathlib.Algebra.MvPolynomial.Funext

/-! Division at distinct spectator coordinates followed by polynomial
continuation, including the repeated spectator coordinates of B.22. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalAdjoint JainA02PhysicalDelta
open JainA02PhysicalHilbert JainA01OriginalHamiltonian JainA05LocalKernel JainA09Profile
open JainA06

variable {N q m M : ℕ} (e : Fin (N+1) ≃ Fin 6 ⊕ Fin (q+1)) (c : ℂ)

theorem spectator_poly (L : P 5 →ₗ[ℂ] ℂ) (Q : P N) :
    ∃ A : P q, ∀ y, eval y A = L (freeze e c y Q) := by
  let f : FluxSpace N Q.totalDegree := ⟨Q,degreeOf_le_totalDegree Q⟩
  refine ⟨∑ v : Config q Q.totalDegree,
    configMonomial v * C (L (push c (slice e v f).val)),?_⟩
  intro y
  change _ = L (freeze e c y f.val)
  rw [freeze_slice,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul,eval_C,map_smul,smul_eq_mul]

theorem continued {f : FluxSpace N M} (hf : f.val ∈ K N (m+1))
    (hq : ∀ S, QAt (m+1) S (physicalEquiv _ _ f) = 0)
    {Q : P N} (he : f.val = Delta N ^ m * Q) (y : Fin (q+1) → ℂ) :
    test (m+1) (Delta 5 ^ m * freeze e c y Q) = 0 := by
  let L := (ell (m+1)).comp (LinearMap.mul ℂ (P 5) (Delta 5 ^ m))
  obtain ⟨A,hA⟩ := spectator_poly e c L Q
  have hz : mask q c * A = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_zero,hA]
    by_cases h : eval z (mask q c) = 0
    · exact mul_eq_zero_of_left h _
    exact mul_eq_zero_of_right _ (off_mask e c z hf hq he h)
  have ha := (mul_eq_zero.mp hz).resolve_left (mask_ne c)
  exact (hA y).symm.trans (by rw [ha,map_zero])

end FQHEResearch.SingleHole.Six
