import FQHEResearch.ChargedF06CandidateDegree
import FQHEResearch.JainA02OriginalEq13

/-! Homogeneity and the original flux bound for the P.24 candidate. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02PhysicalDelta JainA06
open JainA02OriginalEq13 JainA02AlgebraicZeroUpper JainA02FluxBasis

theorem seed_grade (l : ℕ) : IsHomogeneous (seed l) ((l+1).choose 2*2+2*l) := by
  have hl := (Delta_grade l 2).rename_isHomogeneous (f:=Fin.castAdd 2)
  have hr := (Delta_grade 1 (2*l)).rename_isHomogeneous (f:=Fin.natAdd (l+1))
  unfold seed
  simpa [Nat.choose] using hl.mul hr

theorem symSeed_grade (l : ℕ) : IsHomogeneous (symSeed l) ((l+1).choose 2*2+2*l) := by
  unfold symSeed
  apply IsHomogeneous.sum
  intro σ _
  exact (seed_grade l).rename_isHomogeneous

theorem omega_grade (l p : ℕ) :
    IsHomogeneous (omega l p) ((l+3).choose 2*(p-1)+((l+1).choose 2*2+2*l)) :=
  (Delta_grade (l+2) (p-1)).mul (symSeed_grade l)

theorem omega_flux (l k p : ℕ) (hl : l ≤ k) (hp : 1 ≤ p) :
    omega l p ∈ FluxSpace (l+2) (flux k p) := by
  intro i
  refine (omega_degree l p i).trans ?_
  have hh := Nat.mul_le_mul_left (p-1) (show l+2 ≤ k+2 by omega)
  have hp' : p-1+1 = p := by omega
  unfold flux
  rw [show 2*(k+3)-1 = 2*k+5 by omega]
  have he : (p*(2*k+5)+(k+3)-2)+2 = p*(2*k+5)+(k+3) := Nat.sub_add_cancel (by omega)
  nlinarith

end FQHEResearch.OrderJump
