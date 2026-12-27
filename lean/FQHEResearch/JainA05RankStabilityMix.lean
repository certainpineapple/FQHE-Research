import FQHEResearch.JainA05RankStabilityWedge
import FQHEResearch.JainA05LocalRows

/-! Paper I, §11. The coordinates used in the wedge are the
literal expansion in B01's power-dependent polynomial rows. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows

variable {a p q m : ℕ}

private theorem unit_rows (b : Fin 2 × Fin a) :
    chargedCoefficientPolynomial (fun i => (Pi.single b 1 : Fin 2 × Fin a → ℂ) (0,i)) =
      chargedBasisF b ∧
    chargedCoefficientPolynomial (fun i => (Pi.single b 1 : Fin 2 × Fin a → ℂ) (1,i)) =
      chargedBasisG b := by
  obtain ⟨k,j⟩ := b
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;>
    simp [chargedCoefficientPolynomial, chargedBasisF, chargedBasisG, Pi.single_apply, apply_ite,
      ite_mul]

noncomputable def powerBasis (κ c : ℂ) (b : Fin 2 × Fin a) : Row :=
  (chargedPowerBasisA κ c b, chargedPowerBasisB b)

theorem literalRow_expansion (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (x : Fin 2 × Fin (m+2) → ℂ) :
    (chargedPowerLiteralRowEquiv p m q hp hm x).val =
      ∑ b, x b • powerBasis (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p) b := by
  let L := (chargedPowerLiteralE p m q).subtype.comp
    (chargedPowerLiteralRowEquiv p m q hp hm).toLinearMap
  have he (b : Fin 2 × Fin (m+2)) :
      L (Pi.single b 1) = powerBasis (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p) b := by
    let F := chargedCoefficientPolynomial
      (fun i => (Pi.single b 1 : Fin 2 × Fin (m+2) → ℂ) (0,i))
    let G := chargedCoefficientPolynomial
      (fun i => (Pi.single b 1 : Fin 2 × Fin (m+2) → ℂ) (1,i))
    change (chargedPowerRowA (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p) F G,
      chargedPhysicalRowB F G) = _
    dsimp only [F,G]
    rw [(unit_rows b).1,(unit_rows b).2]
    rfl
  have hs : ∑ b, x b • (Pi.single b 1 : Fin 2 × Fin (m+2) → ℂ) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change L x = _
  simpa only [map_sum, map_smul, he] using congrArg L hs.symm

theorem clearedPair_expansion (L : ℕ) (ha : 2 ≤ a) (hp : 1 ≤ p) (hm : a-2+4 ≤ q+1)
    (i : Fin (2*a)) :
    clearedPair p q L i =
      ∑ b, rowCoords L ha hp hm i b •
        powerBasis (chargedPowerKappa p (a-2+2) (q+1)) (chargedPowerC p) b := by
  rw [← literalRow_expansion hp hm]
  unfold rowCoords
  rw [LinearEquiv.apply_symm_apply]
  rfl

end FQHEResearch.JainA05RankStability.Exterior
