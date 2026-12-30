import FQHEResearch.ChargedB03Freeze
import FQHEResearch.JainA05RankStabilityVandermonde

/-! The outside Vandermonde and the cross factors may be removed
from the degree-15p+3 test off their common exceptional locus. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta JainDifferencePrime
open JainA05RowPermutation JainA05RankStability.Exterior JainA06

variable {N q m : ℕ} (e : Fin (N+1) ≃ Fin 6 ⊕ Fin (q+1))
  (c : ℂ) (y : Fin (q+1) → ℂ)

noncomputable def mask (q : ℕ) (c : ℂ) : P q :=
  Delta q * ∏ j, (X j - C c)

theorem mask_ne : mask q c ≠ 0 := by
  apply mul_ne_zero (Delta_ne _)
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ h
  have he := congrArg (eval (fun _ => c+1)) h
  simp at he

theorem freeze_delta_in :
    freeze e c y (rename (fun i : Fin 6 => e.symm (.inl i)) (Delta 5)) = Delta 5 := by
  simp only [Delta,map_prod,difference,map_sub,rename_X,freeze_in,add_sub_add_right_eq_sub]

theorem freeze_delta_out :
    freeze e c y (rename (fun i : Fin (q+1) => e.symm (.inr i)) (Delta q)) =
      C (eval y (Delta q)) := by
  simp only [Delta,map_prod,difference,map_sub,rename_X,freeze_out,eval_X]

theorem freeze_delta (hy : eval y (mask q c) ≠ 0) (m : ℕ) :
    ∃ R : P 5, constantCoeff R ≠ 0 ∧ freeze e c y (Delta N ^ m) = R * Delta 5 ^ m := by
  let d := outsideFirst e (Equiv.refl _)
  obtain ⟨b,hb,he⟩ := jastrow_split d m
  rw [charged_eq_Delta,charged_eq_Delta,charged_eq_Delta,map_pow,map_pow] at he
  have ho : freeze e c y (rename (outIdx d) (Delta q)) = C (eval y (Delta q)) :=
    freeze_delta_out e c y
  have hi : freeze e c y (rename (inIdx d) (Delta 5)) = Delta 5 :=
    freeze_delta_in e c y
  rw [mask,map_mul,map_prod] at hy
  refine ⟨C b * (C (eval y (Delta q)) ^ m) * freeze e c y (cross d m),?_,?_⟩
  · rw [map_mul,map_mul,map_pow,constantCoeff_C,constantCoeff_C]
    apply mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ (left_ne_zero_of_mul hy)))
    rw [cross,map_pow,map_pow]
    apply pow_ne_zero
    rw [map_prod,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [map_prod,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) j hj
    rw [map_sub,eval_X,eval_C] at h
    change constantCoeff (freeze e c y (X (e.symm (.inr j)) - X (e.symm (.inl i)))) ≠ 0
    simpa only [map_sub,freeze_out,freeze_in,map_add,constantCoeff_X,zero_add,
      constantCoeff_C] using h
  · rw [he,Algebra.smul_def,algebraMap_eq,map_mul,map_mul,map_mul,map_pow,map_pow,hi,ho]
    simp only [freeze,aeval_C,algebraMap_eq]
    ac_rfl

end FQHEResearch.SingleHole.Six
