import FQHEResearch.JainElectronicCountRegroup
import FQHEResearch.JainElectronicGlobalChain

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainElectronicExactGlobalCount
open FQHEResearch.JainElectronicCountRegroup
open FQHEResearch.JainElectronicSignedCounts
open FQHEResearch.JainElectronicBooleanFrame
open FQHEResearch.JainElectronicLocalChoices
open FQHEResearch.JainElectronicEnumeration
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainSaturatedDegree

def countInput {n q : ℕ} (k : Fin n → Fin (q+1)) (c : Fin n × Bool) : ℕ :=
  if c.2 then q*(2*c.1.val)+(q-(k c.1).val) else q*(2*c.1.val)+(k c.1).val

theorem actualFamily_countInput {n q : ℕ} (u : Fin n → Fin q → Bool)
    (c : Fin n × Bool) :
    inputExponent (actualFamily u) c=countInput (countVector u) c := by
  rcases c with ⟨i,b⟩
  have h := actual_input_pair (actualFamily u) (actualFamily_pairPreserving u) i
  rw [actualFamily_swapCount] at h
  cases b
  · exact h.1
  · exact h.2.1

def countMatches {n q : ℕ} (k : Fin n → Fin (q+1)) (m : Fin n × Bool → ℕ)
    (o : Fin n → Equiv.Perm Bool) : Prop :=
  ∀ c,m c=countInput k c+(columnLabel o c).val

instance {n q : ℕ} (k : Fin n → Fin (q+1)) (m : Fin n × Bool → ℕ)
    (o : Fin n → Equiv.Perm Bool) : Decidable (countMatches k m o) := by
  unfold countMatches
  infer_instance

noncomputable def countDet (n q : ℕ) (M : ℝ) (m : Fin n × Bool → ℕ)
    (k : Fin n → Fin (q+1)) : ℝ :=
  ∑ o : Fin n → Equiv.Perm Bool, if countMatches k m o then
    (orientedMatrix M (fun c => (countInput k c : ℝ)) o).det else 0

/-- Literal coefficient of the actual fully expanded projected
polynomial, expressed as a complete finite sum over count vectors
with exact signed multiplicity and real physical determinants.
All q Vandermonde copy assignments have now been aggregated. -/
theorem coefficient_exact_global_count_sum (n q : ℕ) (M : ℝ)
    (hq : 1≤q) (m : Fin n × Bool → ℕ)
    (hroot : ∀ j (hj : j≤n),
      (∑ c : Fin j × Bool,m (prefixEmbed hj c))=rootAdjusted q j) :
    MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial n q M) =
      ∑ k : Fin n → Fin (q+1),(∏ j,signedCountWeight q (k j))*countDet n q M m k := by
  classical
  rw [coefficient_exact_pair_orientation_sum n q M hq m hroot]
  let P (π : Fin q → Equiv.Perm (Fin n × Bool)) := pairPreserving π
  let F (π : Fin q → Equiv.Perm (Fin n × Bool)) : ℝ :=
    ∑ o : Fin n → Equiv.Perm Bool, if orientationMatches π m o then
      vandermondeSign π*(orientedMatrix M (fun c => (inputExponent π c : ℝ)) o).det else 0
  change (∑ π,if P π then F π else 0)=_
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := P) (Finset.univ.filter P) (by intro π; simp) F]
  rw [← (booleanFrameEquiv n q).sum_comp]
  change (∑ u : Fin n → Fin q → Bool,F (actualFamily u))=_
  have he (u : Fin n → Fin q → Bool) :
      F (actualFamily u) =
        (∏ j,boolSign (u j))*countDet n q M m (countVector u) := by
    unfold F countDet
    rw [actualFamily_sign,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    have hm : orientationMatches (actualFamily u) m o ↔
        countMatches (countVector u) m o := by
      unfold orientationMatches countMatches
      simp_rw [actualFamily_countInput]
    by_cases h : orientationMatches (actualFamily u) m o
    · rw [if_pos h,if_pos (hm.mp h)]
      simp_rw [actualFamily_countInput]
    · rw [if_neg h,if_neg (fun hc => h (hm.mpr hc))]
      simp
  simp_rw [he]
  exact global_count_regroup n q (countDet n q M m)

end FQHEResearch.JainElectronicExactGlobalCount
