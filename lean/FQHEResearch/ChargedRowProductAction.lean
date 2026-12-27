import FQHEResearch.ChargedRowOperatorCommutation
import FQHEResearch.ChargedProjectedTensor

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedBasisF {a : ℕ} (r : Fin 2 × Fin a) : ℂ[X] :=
  if r.1=0 then X^r.2.val else 0

noncomputable def chargedBasisG {a : ℕ} (r : Fin 2 × Fin a) : ℂ[X] :=
  if r.1=0 then 0 else X^r.2.val

noncomputable def chargedBasisRowAt {a q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (r : Fin 2 × Fin a) (p : MvPolynomial (Fin (q+1)) ℂ) :
    MvPolynomial (Fin (q+1)) ℂ :=
  chargedRowAt i (chargedPhysicalRowA κ (chargedBasisF r) (chargedBasisG r))
    (chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)) p

theorem chargedPartial_product_off {q : ℕ} (i : Fin (q+1))
    (S : Finset (Fin (q+1))) (hi : i∉S) (k : Fin (q+1)→ℕ) :
    chargedPartial i (∏ j∈S,(MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k j)=0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using chargedPartial_C i 1
  | @insert j S hj ih =>
    have hne : j≠i := fun e=>hi (e ▸ Finset.mem_insert_self j S)
    have hi' : i∉S := fun hm=>hi (Finset.mem_insert_of_mem hm)
    rw [Finset.prod_insert hj,chargedPartial_mul,chargedPartial_Xpow,if_neg hne,ih hi']
    ring

theorem chargedBasisRowAt_single_power {a q : ℕ} (κ : ℂ)
    (i : Fin (q+1)) (r : Fin 2 × Fin a) (k : ℕ) :
    chargedBasisRowAt κ i r (chargedLiftRow i (X^k)) =
      MvPolynomial.C (chargedPhysicalRowWeight κ r k)*
        (MvPolynomial.X i)^chargedPhysicalRowExponent r k := by
  classical
  by_cases h : r.1=0
  · simpa [chargedBasisRowAt,chargedBasisF,chargedBasisG,chargedPhysicalRowWeight,
      chargedPhysicalRowExponent,h] using chargedRowAt_lift_f_monomial i κ r.2.val k
  · simpa [chargedBasisRowAt,chargedBasisF,chargedBasisG,chargedPhysicalRowWeight,
      chargedPhysicalRowExponent,h] using chargedRowAt_lift_g_monomial i κ r.2.val k

theorem chargedBasisRowAt_product {a q : ℕ} (κ c : ℂ) (i : Fin (q+1))
    (r : Fin 2 × Fin a) (k : Fin (q+1)→ℕ) :
    chargedBasisRowAt κ i r
      (MvPolynomial.C c*(∏ j : Fin (q+1),(MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k j)) =
      MvPolynomial.C (c*chargedPhysicalRowWeight κ r (k i))*
      (∏ j : Fin (q+1),(MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^
        (Function.update k i (chargedPhysicalRowExponent r (k i))) j) := by
  classical
  let H : MvPolynomial (Fin (q+1)) ℂ :=
    MvPolynomial.C c * (∏ j∈(Finset.univ : Finset (Fin (q+1))).erase i,
      (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k j)
  have hH : chargedPartial i H=0 := by
    dsimp [H]
    rw [chargedPartial_mul,chargedPartial_C,chargedPartial_product_off i _ (by simp)]
    ring
  have hp : MvPolynomial.C c*(∏ j : Fin (q+1),(MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k j) =
      H*chargedLiftRow i (X^(k i)) := by
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp [H,chargedLiftRow]
    <;> ring
  have hw : chargedBasisRowAt κ i r (H*chargedLiftRow i (X^(k i))) =
      H*chargedBasisRowAt κ i r (chargedLiftRow i (X^(k i))) := by
    exact chargedRowAt_mul_independent i _ _ H _ hH
  rw [hp,hw,chargedBasisRowAt_single_power,map_mul]
  rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod :
      (∏ j∈(Finset.univ : Finset (Fin (q+1))).erase i,
        (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^
          (Function.update k i (chargedPhysicalRowExponent r (k i))) j) =
      ∏ j∈(Finset.univ : Finset (Fin (q+1))).erase i,
        (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [Function.update_self,hprod]
  dsimp [H]
  ring

theorem chargedBasisRowAt_add {a q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (r : Fin 2 × Fin a) (p v : MvPolynomial (Fin (q+1)) ℂ) :
    chargedBasisRowAt κ i r (p+v)=chargedBasisRowAt κ i r p+chargedBasisRowAt κ i r v :=
  chargedRowAt_add i _ _ p v

theorem chargedBasisRowAt_commute {a q : ℕ} (κ : ℂ) (i j : Fin (q+1))
    (hne : i≠j) (r t : Fin 2 × Fin a) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedBasisRowAt κ i r (chargedBasisRowAt κ j t p)=
      chargedBasisRowAt κ j t (chargedBasisRowAt κ i r p) :=
  chargedRowAt_commute i j hne _ _ _ _ p

end FQHEResearch
