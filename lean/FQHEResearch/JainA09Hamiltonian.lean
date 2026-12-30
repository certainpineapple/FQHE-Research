import FQHEResearch.JainA09Readout
import FQHEResearch.JainA09Boundary

/-! Paper I, §§26–27. Haar Hamiltonians with the intrinsic
highest-weight coefficient spaces. -/

namespace FQHEResearch.JainA09Hamiltonian
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA09Readout
open FQHEResearch.JainA09Comparison
open FQHEResearch.JainA09Coefficients
open FQHEResearch.JainA09Profile
open FQHEResearch.JainA09Average
open FQHEResearch.JainA09Exchange
open FQHEResearch.JainA09Rule
open FQHEResearch.JainA09Pole
open FQHEResearch.JainA09Boundary
open FQHEResearch.JainA09Orbit

variable {N M p : ℕ}

noncomputable def term (A : Submodule ℂ (P 5)) (p : ℕ) (S : Finset (Fin (N+1))) :
    H N M →ₗ[ℂ] H N M :=
  if hS : S.card = 6 then
    twirl S (readout (frameFor S hS) (sixCut p) A).toContinuousLinearMap
  else 0

noncomputable def six (p : ℕ) (A : Submodule ℂ (P 5)) : H N M →ₗ[ℂ] H N M :=
  ∑ S : Finset (Fin (N+1)), term A p S

noncomputable def four (p : ℕ) (A : Submodule ℂ (P 3)) : H 3 M →ₗ[ℂ] H 3 M :=
  twirl Finset.univ (test (6*p) A).toContinuousLinearMap

theorem six_zero (p : ℕ) (A : Submodule ℂ (P 5)) (x : H N M) :
    six p A x = 0 ↔ ∀ S : Finset (Fin (N+1)), term A p S x = 0 := by
  rw [six,LinearMap.sum_apply]
  constructor
  · intro h S
    have hn (T : Finset (Fin (N+1))) (_ : T ∈ Finset.univ) :
        0 ≤ (@inner ℂ _ _ x (term A p T x)).re := by
      unfold term
      split
      · exact twirl_nonneg _ _ _
      · simp
    have hl := Finset.single_le_sum hn (Finset.mem_univ S)
    rw [← Complex.re_sum,← inner_sum,h,inner_zero_right,Complex.zero_re] at hl
    have hz := le_antisymm hl (hn S (Finset.mem_univ _))
    unfold term at hz ⊢
    by_cases hS : S.card = 6
    · rw [dif_pos hS] at hz ⊢
      exact twirl_form_zero _ _ _ hz
    · rw [dif_neg hS]
      rfl
  · exact fun h => Finset.sum_eq_zero (fun S _ => h S)

theorem six_iff (f : FluxSpace N M) (hs : Statistics p f.val) :
    six p (allowedSix p) (physicalEquiv _ _ f) = 0 ↔ Passes p (physicalEquiv _ _ f) := by
  rw [six_zero]
  constructor
  · intro h S hS
    apply (six_twirl S hS f hs).mp
    simpa only [term,dif_pos hS] using h S
  · intro h S
    unfold term
    split
    · rename_i hS
      exact (six_twirl S hS f hs).mpr (h S hS)
    · rfl

theorem four_iff (f : FluxSpace 3 M) (hs : Statistics p f.val) :
    four p (allowedFour p) (physicalEquiv _ _ f) = 0 ↔
      physicalEquiv _ _ f ∈ accepted Finset.univ (6*p) (fourPeak p) := by
  apply twirl_pole
  intro g
  have hi := sector_global 3 p M
  have hx := (invariant_iff _ _).mp hi g _ ((sector_stats f).mpr hs)
  have hy := stable_pole hi (6*p) _ hx
  have he : ∀ x : H 3 M, x ∈ sector 3 p M → Statistics p (polynomial _ _ x) := by
    intro x
    obtain ⟨u,rfl⟩ := (physicalEquiv 3 M).surjective x
    rw [polynomial_apply,sector_stats]
    exact id
  change test _ _ _ = 0 ↔ _
  rw [allowedFour,test_zero _ (profile_bound _ _ _),profile_iff,and_iff_right (he _ hy)]
  rfl

end FQHEResearch.JainA09Hamiltonian
