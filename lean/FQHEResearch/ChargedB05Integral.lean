import FQHEResearch.ChargedB05Spinor
import FQHEResearch.ChargedB02PowerQPPhysical
import FQHEResearch.JainA02FluxBasis

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial PowerQP JainA02FluxBasis
open SingleQP hiding Row

variable {q p m : ℕ}

noncomputable def occupied (q : ℕ) :=
  chargedQPWedgeTensor (chargedQPOccupiedMatrix (id : Fin (q+1) → Fin (q+1)))

noncomputable def normFactor (p m q : ℕ) : ℂ :=
  (chargedQPQuadraticDen (p*q+m))^(q+1)

theorem normFactor_ne (p m q : ℕ) : normFactor p m q ≠ 0 :=
  pow_ne_zero _ (chargedQPQuadraticDen_ne _)

def Represents (D m : ℕ) (R : Fin (q+1) → SingleQP.Row)
    (F G H : Fin (q+1) → ℂ[X]) : Prop :=
  ∀ i, Bounds m (F i) (G i) (H i) ∧
    chargedQPSecondPhysicalA ((D+m+2:ℕ):ℂ) (F i) (G i) (H i) = (R i).1 ∧
    chargedQPSecondPhysicalB ((D+m+2:ℕ):ℂ) (F i) (G i) (H i) = (R i).2.1 ∧
    chargedB02HighestC (F i) (G i) (H i) = (R i).2.2

theorem spinors {D m : ℕ} (R : Fin (q+1) → SingleQP.Row)
    (hR : ∀ i,Physical D m (R i)) :
    ∃ F G H, Represents D m R F G H := by
  unfold Physical at hR
  choose F G H h using hR
  exact ⟨F,G,H,fun i=>⟨⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,(h i).2.2.2⟩⟩

/-- Restore the common sphere factor in B.12. This is the integral
against the full occupied wedge times the Jastrow factor. -/
theorem integral_alt (R : Fin (q+1) → SingleQP.Row)
    (F G H : Fin (q+1) → ℂ[X]) (hr : Represents (p*q) m R F G H) :
    normFactor p m q • actualProjection p m F G H (occupied q) =
      alt R (chargedVandermonde^p) := by
  let A := fun i => (R i).1
  let B := fun i => (R i).2.1
  let C₀ := fun i => (R i).2.2
  have hb := fun i => (hr i).1
  have hrow (i : Fin (q+1)) (k : ℕ) (hk : k≤p*q) :
      (chargedQPRowAction (A i) (B i) (C₀ i) (X^k)).natDegree≤p*q+m := by
    dsimp only [A,B,C₀]
    rw [←(hr i).2.1,←(hr i).2.2.1,←(hr i).2.2.2]
    exact chargedQPSecondPhysicalRow_degree (p*q) m k (F i) (G i) (H i) hk
      (hb i).1 (hb i).2.1 (hb i).2.2
  have hW (i : Fin (q+1)) (k : ℕ) (j : Fin (p*q+m+1)) (hk : k≤p*q) :
      chargedQPQuadraticDen (p*q+m)*chargedQPPhysicalLabelCoeff (p*q+m) F G H i k j=
        (chargedQPRowAction (A i) (B i) (C₀ i) (X^k)).coeff j.val := by
    dsimp only [A,B,C₀]
    rw [←(hr i).2.1,←(hr i).2.2.1,←(hr i).2.2.2]
    exact chargedQPPhysicalLabelCoeff_scaled (p*q) m F G H hb i k hk j
  rw [actualProjection_eq p m F G H hb,MvPolynomial.smul_eq_C_mul,normFactor,
    chargedPowerPhysicalTensorPolynomial_scaled (power:=p) A B C₀ (occupied q)
      (List.finRange (q+1)) (List.nodup_finRange _) (by simp) le_rfl hrow _ _ hW,
    occupied,projected_alt]
  rfl

theorem alt_flux (R : Fin (q+1) → SingleQP.Row)
    (hR : ∀ i,Physical (p*q) m (R i)) :
    alt R (chargedVandermonde^p) ∈ FluxSpace q (p*q+m) := by
  obtain ⟨F,G,H,h⟩ := spinors R hR
  rw [←integral_alt R F G H h]
  apply Submodule.smul_mem
  unfold actualProjection
  apply Submodule.sum_mem
  intro r _
  by_cases hz : integralCoeff p m F G H (occupied q) r = 0
  · rw [hz,map_zero]
    exact Submodule.zero_mem _
  · intro i
    rw [MvPolynomial.degreeOf_monomial_eq _ _ hz]
    exact Nat.le_of_lt_succ (r i).isLt

end FQHEResearch.Exciton
