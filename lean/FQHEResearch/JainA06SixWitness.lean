import FQHEResearch.JainA06SixShell

/-! §14. Increase the flux without changing the affine polynomial.
Eq. (22) reads the same coefficients even though its Riesz vector
depends on the new inner product. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01LocalRieszDirection
open JainA01LocalStatistics JainA01PhysicalPermutations

variable {p M : ℕ}

theorem six_witness (hp : 1 ≤ p) (hm : 5*p+1 ≤ M) :
    ∃ f : FluxSpace 5 M, Before p f.val ∧
      @inner ℂ _ _ (localDirection p M) (physicalEquiv 5 M f) ≠ 0 := by
  obtain ⟨f,hb,hr,he⟩ := six_shell hp
  have hflux : flux 0 p ≤ M := by norm_num [flux]; omega
  let g : FluxSpace 5 M := ⟨f.val, fun i => (f.prop i).trans hflux⟩
  have hx : physicalEquiv 5 M g ∈ exchangeSpace p M := by
    rw [exchange_mem]
    intro σ
    rw [permH,transport_apply,permFlux_of_parity g hb.stats,map_smul]
  have hh : physicalEquiv 5 M g ∈ highRelativeSpan Finset.univ (sixCut p) :=
    (high_relative_iff _ _ _ 0 (Finset.mem_univ _)).mpr hr
  refine ⟨g,hb,?_⟩
  rw [localDirection_inner p M hp _ hx hh]
  simpa only [ellLocal,LinearEquiv.symm_apply_apply] using he

theorem six_nonzero (hp : 1 ≤ p) (hm : 5*p+1 ≤ M) : (sixDirection p M).v ≠ 0 := by
  obtain ⟨f,_,he⟩ := six_witness hp hm
  intro hz
  change localDirection p M = 0 at hz
  exact he (by rw [hz,inner_zero_left])

/-- All the listed multiplets are present at the stated threshold. -/
theorem reduced_nonzero (hp : 1 ≤ p) (hm : 5*p+1 ≤ M) (i : Index p) :
    (reduced hp M i).dir.v ≠ 0 := by
  rcases i with i|i
  · exact pair_nonzero p i (by omega : p-1 ≤ M)
  · fin_cases i
    · exact column_nonzero hp (k:=2) (by decide) (by decide)
        (by simp [bottomFlux]; omega : bottomFlux p 2 ≤ M)
    · exact column_nonzero hp (k:=3) (by decide) (by decide)
        (by simp [bottomFlux]; omega : bottomFlux p 3 ≤ M)
    · exact column_nonzero hp (k:=4) (by decide) (by decide)
        (by simp [bottomFlux]; omega : bottomFlux p 4 ≤ M)
    · exact six_nonzero hp hm

end FQHEResearch.JainA06
