import FQHEResearch.ChargedC01Sweep
import FQHEResearch.JainA05RankStabilityFamily
import FQHEResearch.ChargedCenters
import FQHEResearch.ChargedB02ResidualProjection

/-! The cleared differential rows of (B.42) at arbitrary parameter
values. A marked row lacks exactly its own left denominator. -/

open Polynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA05LocalRows JainA05RowProducts
open JainA05RowSweep JainA05RowPermutation JainA05RankStability.Exterior
noncomputable section

variable {q r : ℕ}

def omitPoint (S : Finset ℂ) (t : Args r) : Option (Fin r) → Finset ℂ
  | none => S
  | some i => by classical exact S.erase (t i)

def insertions (p : ℕ) (t u : Args r) (m : Option (Fin r)) : ℂ[X] :=
  ∏ j, if m = some j then 1 else X - C (t j - p * u j)

def cleared (p : ℕ) (S : Finset ℂ) (t u : Args r) (m : Option (Fin r)) (d : Row) :=
  leftMul (chargedCenterProduct (omitPoint S t m))
    (rightMul (insertions p t u m) (plain d m u))

def prefactor (S : Finset ℂ) (t : Args r) (m : Marks q r) :=
  ∏ a, chargedLiftRow a (chargedCenterProduct (omitPoint S t (m a)))

theorem lift_insertions (p : ℕ) (t u : Args r) (m : Option (Fin r)) (a : Fin (q+1)) :
    chargedLiftRow a (insertions p t u m) = ∏ j, factor p t u a m j := by
  change eval₂RingHom MvPolynomial.C (MvPolynomial.X a) (insertions p t u m) = _
  rw [insertions,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : m = some j
  · simp only [factor,if_pos h,map_one]
  · rw [factor,if_neg h,if_neg h]
    change chargedLiftRow a (X - C _) = _
    rw [chargedLiftRow_sub,chargedLiftRow_C]
    simp [shift,chargedLiftRow]

theorem cleared_sweep (p : ℕ) (S : Finset ℂ) (t u : Args r) (m : Marks q r)
    (d : Fin (q+1) → Row) :
    gauge p t u Finset.univ • sweepRows (chargedVandermonde ^ p)
      (fun a => cleared p S t u (m a) (d a)) =
        prefactor S t m * core p t m d u := by
  rw [show (fun a => cleared p S t u (m a) (d a)) =
      (fun a => leftMul (chargedCenterProduct (omitPoint S t (m a)))
        (rightMul (insertions p t u (m a)) (plain (d a) (m a) u))) from rfl,
    sweep_left_family,sweep_right_family]
  simp only [lift_insertions]
  rw [← mul_smul_comm]
  rw [core,prefactor,input,mul_assoc,← MvPolynomial.smul_eq_C_mul,
    sweepRows_apply,sweepRows_apply,sweep_smul]

def state (p : ℕ) (S : Finset ℂ) (t : Args r) (m : Marks q r)
    (d : Fin (q+1) → Row) (u : Args r) :=
  gauge p t u Finset.univ • localDet p (fun a => cleared p S t u (m a) (d a))

theorem state_sum (p : ℕ) (S : Finset ℂ) (t : Args r) (m : Marks q r) (d : Fin (q+1) → Row)
    (u : Args r) :
    state p S t m d u = ∑ σ : Equiv.Perm (Fin (q+1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      (prefactor S t (m ∘ σ) * core p t (m ∘ σ) (d ∘ σ) u) := by
  rw [state,localDet,JainA02OperatorDeterminant.operatorDet,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [JainA02OperatorDeterminant.signedSweep,smul_comm,← cleared_sweep]
  rfl

theorem state_family (p : ℕ) (S : Finset ℂ) (t : Args r) (m : Marks q r)
    (d : Fin (q+1) → Row) : Family (state p S t m d) := by
  rw [show state p S t m d = _ from funext (state_sum p S t m d)]
  apply fam_sum _ (fun σ u => ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    (prefactor S t (m ∘ σ) * core p t (m ∘ σ) (d ∘ σ) u))
  intro σ _
  exact (reg_const _).smul ((fam_const _).mul (core_family _ _ _ _))

end
end FQHEResearch.ChargedC01
