import FQHEResearch.JainA07Highest

/-! The ordered derivative block in Eq. (90), before summing
against the rising-factorial coefficient. Its index v runs over
labelled configurations. Only v ≤ u with ∑ (uᵢ−vᵢ) = r contribute. -/

open MvPolynomial
namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02GlobalRaise JainA02PhysicalAdjoint
open JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02PhysicalHilbert

variable {M : ℕ}

def bounded (u : Label 5) (h : ∀ i, u i ≤ M) : Config 5 M :=
  fun i => ⟨u i, Nat.lt_succ_of_le (h i)⟩

noncomputable def orderedBlock (M : ℕ) (u : Label 5) (r : ℕ) (F : P 5) :
    Polynomial ℂ :=
  if h : ∀ i, u i ≤ M then
    ∑ v : Config 5 M, Polynomial.C (kernel (bounded u h) v r) *
      D (configExponent v) (globalRaise^[r] F)
  else 0

theorem orderedBlock_move (M : ℕ) (u : Label 5) (r : ℕ) (F : P 5) :
    Polynomial.derivative (orderedBlock M u r F) = orderedBlock M u r (globalRaise F) := by
  unfold orderedBlock
  split
  · have h : globalRaise (globalRaise^[r] F) = globalRaise^[r] (globalRaise F) :=
      (Function.Commute.refl globalRaise).iterate_right _ _
    simp only [map_sum,Polynomial.derivative_C_mul,D_derivative,h]
  · exact map_zero _

theorem up_poly (f : H 5 M) (r : ℕ) :
    (polynomial (descent up r f)).val = globalRaise^[r] (polynomial f).val := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [descent,up,polynomial_raise,Function.iterate_succ_apply']
    exact congrArg globalRaise ih

theorem down_poly (f : H 5 M) (r : ℕ) :
    polynomial (descent down r f) =
      descent (V := ↥(FluxSpace 5 M)) (lowerFlux (N:=5) (M:=M) Finset.univ) r (polynomial f) := by
  obtain ⟨g,rfl⟩ := (physicalEquiv 5 M).surjective f
  rw [down,transported_descent,polynomial,polynomial,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem orderedBlock_coeff (u : Label 5) (r : ℕ) (f : H 5 M) :
    (r.factorial:ℂ) * (orderedBlock M u r (polynomial f).val).coeff 0 =
      coeff u (polynomial (block r f)).val := by
  unfold orderedBlock
  split
  · rename_i h
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul,D_coeff_zero,← up_poly]
    have he : configExponent (bounded u h) = u := by ext; rfl
    rw [block,down_poly]
    exact (lower_coeff (bounded u h) r (polynomial (descent up r f))).symm.trans
      (congrArg (fun a => coeff a
        (descent (V := ↥(FluxSpace 5 M)) (lowerFlux (N:=5) (M:=M) Finset.univ) r
          (polynomial (descent up r f))).val) he)
  · rename_i h
    rw [Polynomial.coeff_zero,mul_zero]
    by_contra hn
    exact h (fun i => (monomial_le_degreeOf i (mem_support_iff.mpr (Ne.symm hn))).trans
      ((polynomial (block r f)).prop i))

end FQHEResearch.JainA07