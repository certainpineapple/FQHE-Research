import FQHEResearch.ChargedWClearedRow
import FQHEResearch.ChargedRowProductAction
import FQHEResearch.ChargedBlockMatrix

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedW_mix_basisF {a d : ℕ} (W : ℂ[X]) (ha : W.natDegree+d≤a)
    (v : Fin 2 × Fin d) :
    (∑ r : Fin 2 × Fin a, (C (chargedBlockMatrix (chargedMultiplyMatrix W) r v)*chargedBasisF r)) =
      W*chargedBasisF v := by
  classical
  simp only [chargedBlockMatrix,chargedBasisF,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · by_cases h : v.1=0
    · have hd : (W*X^v.2.val).natDegree<a := lt_of_le_of_lt natDegree_mul_le
          (by rw [natDegree_X_pow]; have hv := v.2.isLt; omega)
      simpa [h,chargedMultiplyMatrix,chargedCoefficientPolynomial] using
        chargedCoefficientPolynomial_reconstruct (W*X^v.2.val) hd
    · simp [h,Ne.symm h]
  · intro b hb hne
    simp [hne]
  · simp

theorem chargedW_mix_basisG {a d : ℕ} (W : ℂ[X]) (ha : W.natDegree+d≤a)
    (v : Fin 2 × Fin d) :
    (∑ r : Fin 2 × Fin a, (C (chargedBlockMatrix (chargedMultiplyMatrix W) r v)*chargedBasisG r)) =
      W*chargedBasisG v := by
  classical
  simp only [chargedBlockMatrix,chargedBasisG,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (1 : Fin 2)]
  · have h : v.1=0 ∨ v.1=1 := by omega
    rcases h with h|h
    · simp [h]
    · have hd : (W*X^v.2.val).natDegree<a := lt_of_le_of_lt natDegree_mul_le
          (by rw [natDegree_X_pow]; have hv := v.2.isLt; omega)
      simpa [h,chargedMultiplyMatrix,chargedCoefficientPolynomial] using
        chargedCoefficientPolynomial_reconstruct (W*X^v.2.val) hd
  · intro b hb hne
    have hz : b=0 := by omega
    simp [hz]
  · simp

noncomputable def chargedRowFG {q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (F G : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  chargedRowAt i (chargedPhysicalRowA κ F G) (chargedPhysicalRowB F G) p

theorem chargedRowFG_add {q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (F G F' G' : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowFG κ i (F+F') (G+G') p =
      chargedRowFG κ i F G p+chargedRowFG κ i F' G' p := by
  have hb : G+G'-X*(F+F')=(G-X*F)+(G'-X*F') := by ring
  have ha : chargedPhysicalRowA κ (F+F') (G+G') =
      chargedPhysicalRowA κ F G+chargedPhysicalRowA κ F' G' := by
    simp only [chargedPhysicalRowA,hb,Polynomial.derivative_add]
    ring
  have hb' : chargedPhysicalRowB (F+F') (G+G') =
      chargedPhysicalRowB F G+chargedPhysicalRowB F' G' := by
    simp only [chargedPhysicalRowB,hb]
  simp only [chargedRowFG,ha,hb',chargedRowAt,chargedLiftRow_add]
  ring

theorem chargedRowFG_scale {q : ℕ} (κ c : ℂ) (i : Fin (q+1))
    (F G : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowFG κ i (C c*F) (C c*G) p =
      MvPolynomial.C c*chargedRowFG κ i F G p := by
  have hb : C c*G-X*(C c*F)=C c*(G-X*F) := by ring
  have ha : chargedPhysicalRowA κ (C c*F) (C c*G) =
      C c*chargedPhysicalRowA κ F G := by
    simp only [chargedPhysicalRowA,hb,Polynomial.derivative_C_mul]
    ring
  have hb' : chargedPhysicalRowB (C c*F) (C c*G)=C c*chargedPhysicalRowB F G := by
    simp only [chargedPhysicalRowB,hb]
  simp only [chargedRowFG,ha,hb',chargedRowAt,chargedLiftRow_mul,chargedLiftRow_C]
  ring

theorem chargedRowFG_zero {q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowFG κ i 0 0 p=0 := by
  simp [chargedRowFG,chargedRowAt,chargedPhysicalRowA,chargedPhysicalRowB,chargedLiftRow]

theorem chargedRowFG_sum {I : Type*} {q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (S : Finset I) (c : I→ℂ) (F G : I→ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowFG κ i (∑ r∈S,(C (c r)*F r)) (∑ r∈S,(C (c r)*G r)) p =
      ∑ r∈S,(MvPolynomial.C (c r)*chargedRowFG κ i (F r) (G r) p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chargedRowFG_zero]
  | @insert r S hr ih =>
    simp only [Finset.sum_insert hr,chargedRowFG_add,chargedRowFG_scale,ih]

theorem chargedW_mix_row {a d q : ℕ} (κ : ℂ) (W : ℂ[X]) (ha : W.natDegree+d≤a)
    (i : Fin (q+1)) (v : Fin 2 × Fin d) (p : MvPolynomial (Fin (q+1)) ℂ) :
    (∑ r : Fin 2 × Fin a,
      (MvPolynomial.C (chargedBlockMatrix (chargedMultiplyMatrix W) r v)*chargedBasisRowAt κ i r p)) =
      chargedRowFG κ i (W*chargedBasisF v) (W*chargedBasisG v) p := by
  rw [←chargedW_mix_basisF W ha v,←chargedW_mix_basisG W ha v,chargedRowFG_sum]
  rfl

end FQHEResearch
