import FQHEResearch.ChargedB01PowerWCleared
import FQHEResearch.ChargedWBasisMixture

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerRowFG {q : ℕ} (κ c₀ : ℂ) (i : Fin (q+1))
    (F G : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  chargedRowAt i (chargedPowerRowA κ c₀ F G) (chargedPhysicalRowB F G) p

theorem chargedPowerRowFG_add {q : ℕ} (κ c₀ : ℂ) (i : Fin (q+1))
    (F G F' G' : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerRowFG κ c₀ i (F+F') (G+G') p =
      chargedPowerRowFG κ c₀ i F G p+chargedPowerRowFG κ c₀ i F' G' p := by
  have hb : G+G'-X*(F+F')=(G-X*F)+(G'-X*F') := by ring
  have ha : chargedPowerRowA κ c₀ (F+F') (G+G') =
      chargedPowerRowA κ c₀ F G+chargedPowerRowA κ c₀ F' G' := by
    simp only [chargedPowerRowA,hb,Polynomial.derivative_add]
    ring
  have hb' : chargedPhysicalRowB (F+F') (G+G') =
      chargedPhysicalRowB F G+chargedPhysicalRowB F' G' := by
    simp only [chargedPhysicalRowB,hb]
  simp only [chargedPowerRowFG,ha,hb',chargedRowAt,chargedLiftRow_add]
  ring

theorem chargedPowerRowFG_scale {q : ℕ} (κ c₀ c : ℂ) (i : Fin (q+1))
    (F G : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerRowFG κ c₀ i (C c*F) (C c*G) p =
      MvPolynomial.C c*chargedPowerRowFG κ c₀ i F G p := by
  have hb : C c*G-X*(C c*F)=C c*(G-X*F) := by ring
  have ha : chargedPowerRowA κ c₀ (C c*F) (C c*G) =
      C c*chargedPowerRowA κ c₀ F G := by
    simp only [chargedPowerRowA,hb,Polynomial.derivative_C_mul]
    ring
  have hb' : chargedPhysicalRowB (C c*F) (C c*G)=C c*chargedPhysicalRowB F G := by
    simp only [chargedPhysicalRowB,hb]
  simp only [chargedPowerRowFG,ha,hb',chargedRowAt,chargedLiftRow_mul,chargedLiftRow_C]
  ring

theorem chargedPowerRowFG_zero {q : ℕ} (κ c₀ : ℂ) (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerRowFG κ c₀ i 0 0 p=0 := by
  simp [chargedPowerRowFG,chargedRowAt,chargedPowerRowA,chargedPhysicalRowB,chargedLiftRow]

theorem chargedPowerRowFG_sum {I : Type*} {q : ℕ} (κ c₀ : ℂ) (i : Fin (q+1))
    (S : Finset I) (c : I→ℂ) (F G : I→ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerRowFG κ c₀ i (∑ r∈S,(C (c r)*F r)) (∑ r∈S,(C (c r)*G r)) p =
      ∑ r∈S,(MvPolynomial.C (c r)*chargedPowerRowFG κ c₀ i (F r) (G r) p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chargedPowerRowFG_zero]
  | @insert r S hr ih =>
    simp only [Finset.sum_insert hr,chargedPowerRowFG_add,chargedPowerRowFG_scale,ih]

theorem chargedPowerW_mix_row {a d q : ℕ} (κ c₀ : ℂ) (W : ℂ[X]) (ha : W.natDegree+d≤a)
    (i : Fin (q+1)) (v : Fin 2 × Fin d) (p : MvPolynomial (Fin (q+1)) ℂ) :
    (∑ r : Fin 2 × Fin a,
      (MvPolynomial.C (chargedBlockMatrix (chargedMultiplyMatrix W) r v)*chargedPowerRowFG κ c₀ i (chargedBasisF r) (chargedBasisG r) p)) =
      chargedPowerRowFG κ c₀ i (W*chargedBasisF v) (W*chargedBasisG v) p := by
  rw [←chargedW_mix_basisF W ha v,←chargedW_mix_basisG W ha v,chargedPowerRowFG_sum] <;> rfl

end FQHEResearch
