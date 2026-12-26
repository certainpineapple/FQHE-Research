import FQHEResearch.JainElectronicOrientation

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainElectronicEnumeration
open FQHEResearch.JainElectronicOrientation
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSaturatedDegree

def pairPreserving {n q : ℕ}
    (π : Fin q → Equiv.Perm (Fin n × Bool)) : Prop :=
  ∀ (f : Fin q) (i : Fin n) (b : Bool), (π f (i,b)).1=i

instance {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool)) :
    Decidable (pairPreserving π) := by unfold pairPreserving; infer_instance

def orientationMatches {n q : ℕ}
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (m : Fin n × Bool → ℕ)
    (o : Fin n → Equiv.Perm Bool) : Prop :=
  ∀ c,m c=inputExponent π c+(columnLabel o c).val

instance {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → ℕ) (o : Fin n → Equiv.Perm Bool) :
    Decidable (orientationMatches π m o) := by unfold orientationMatches; infer_instance

theorem orientationMatches_unique {n q : ℕ}
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (m : Fin n × Bool → ℕ)
    (o t : Fin n → Equiv.Perm Bool)
    (ho : orientationMatches π m o) (ht : orientationMatches π m t) :
    o=t := by
  funext i
  ext b
  have hv := Nat.add_left_cancel ((ho (i,b)).symm.trans (ht (i,b)))
  change (rowLabel (i,o i b)).val=(rowLabel (i,t i b)).val at hv
  cases h : o i b <;> cases k : t i b <;>
    simp [rowLabel,h,k] at hv ⊢ <;> omega

/-- If no row permutation yields the requested exponent vector,
the actual restricted determinant vanishes, term by term. -/
theorem restrictedMatrix_zero_of_no_match {n q : ℕ} (M : ℝ)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (m : Fin n × Bool → ℕ)
    (h : ¬ ∃ σ : Equiv.Perm (Fin n × Bool),∀ c,shiftedOutput π σ c=m c) :
    (outputRestrictedMatrix M π m).det=0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hσ : ¬ ∀ c,shiftedOutput π σ c=m c := fun e => h ⟨σ,e⟩
  obtain ⟨c,hc⟩ := not_forall.mp hσ
  have hz : (∏ i,outputRestrictedMatrix M π m (σ i) i)=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    have hc' : ¬ inputExponent π c+(rowLabel (σ c)).val=m c := hc
    simp [outputRestrictedMatrix,hc']
  simp [hz]

/-- All actual coefficient terms can be enumerated by pair-preserving
Vandermonde permutations and a uniquely matching Slater orientation.
The unmatched determinant is zero rather than silently dropped.
No root coefficient denominator is used here. -/
theorem coefficient_exact_pair_orientation_sum (n q : ℕ) (M : ℝ)
    (hq : 1≤q) (m : Fin n × Bool → ℕ)
    (hroot : ∀ j (hj : j≤n),
      (∑ c : Fin j × Bool,m (prefixEmbed hj c))=rootAdjusted q j) :
    MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial n q M) =
      ∑ π : Fin q → Equiv.Perm (Fin n × Bool),
        if pairPreserving π then
          ∑ o : Fin n → Equiv.Perm Bool,
            if orientationMatches π m o then
              vandermondeSign π *
                (orientedMatrix M (fun c => (inputExponent π c : ℝ)) o).det
            else 0
        else 0 := by
  classical
  rw [shiftedProjected_coeff_det]
  apply Finset.sum_congr rfl
  intro π _
  by_cases hp : pairPreserving π
  · rw [if_pos hp]
    by_cases ho : ∃ o,orientationMatches π m o
    · obtain ⟨o,ho⟩ := ho
      rw [restrictedMatrix_eq_oriented M π m o ho,
        Finset.sum_eq_single o]
      · rw [if_pos ho]
      · intro t _ hto
        exact if_neg (fun ht => hto (orientationMatches_unique π m t o ht ho))
      · simp
    · have hn : ¬ ∃ σ : Equiv.Perm (Fin n × Bool),∀ c,shiftedOutput π σ c=m c := by
        rintro ⟨σ,hσ⟩
        obtain ⟨o,hoe⟩ := matched_row_orientation hq π σ m hσ hroot
        apply ho
        refine ⟨o,fun c => ?_⟩
        exact (hσ c).symm.trans (by simp only [shiftedOutput,hoe])
      rw [restrictedMatrix_zero_of_no_match M π m hn,mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro o _
      exact if_neg (fun h => ho ⟨o,h⟩)
  · rw [if_neg hp]
    have hn : ¬ ∃ σ : Equiv.Perm (Fin n × Bool),∀ c,shiftedOutput π σ c=m c := by
      rintro ⟨σ,hσ⟩
      exact hp (matched_vandermonde_pair_preserving hq π σ m hσ hroot)
    rw [restrictedMatrix_zero_of_no_match M π m hn,mul_zero]

end FQHEResearch.JainElectronicEnumeration
