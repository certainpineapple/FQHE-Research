import FQHEResearch.ChargedWBasisMixture

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedWCross {q : ℕ} (W : ℂ[X]) : MvPolynomial (Fin (q+1)) ℂ :=
  ∏ i : Fin (q+1),(chargedLiftRow i W)^4

theorem chargedPartial_W_product_off {q : ℕ} (i : Fin (q+1))
    (W : ℂ[X]) (S : Finset (Fin (q+1))) (hi : i∉S) :
    chargedPartial i (∏ j∈S,(chargedLiftRow j W)^4)=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chargedPartial_C i 1
  | @insert j S hj ih =>
    have hne : j≠i := by intro he; subst j; exact hi (Finset.mem_insert_self _ _)
    have hi' : i∉S := fun h=>hi (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hj,chargedPartial_mul,chargedPartial_pow_four,
      chargedPartial_lift_other i j hne,ih hi']
    ring

theorem chargedRowFG_W_cross {q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (W F G : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowFG κ i (W*F) (W*G) (chargedWCross W*p) =
      chargedWCross W*chargedClearedPhysicalRow κ i W (C (7/2)*W.derivative) F G p := by
  classical
  let R : MvPolynomial (Fin (q+1)) ℂ :=
    ∏ j∈(Finset.univ : Finset (Fin (q+1))).erase i,(chargedLiftRow j W)^4
  have hR : chargedPartial i R=0 := chargedPartial_W_product_off i W _ (by simp)
  have he : chargedWCross W=(chargedLiftRow i W)^4*R := by
    unfold chargedWCross
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [he,show (chargedLiftRow i W)^4*R*p = R*((chargedLiftRow i W)^4*p) by ring]
  unfold chargedRowFG
  rw [chargedRowAt_mul_independent i _ _ R _ hR,chargedRowAt_W_quotient]
  ring

noncomputable def chargedWRowsApply {d q : ℕ} (κ : ℂ) (W : ℂ[X])
    (r : Fin (q+1)→Fin 2 × Fin d) :
    List (Fin (q+1))→MvPolynomial (Fin (q+1)) ℂ→MvPolynomial (Fin (q+1)) ℂ
  | [],p => p
  | i::l,p => chargedRowFG κ i (W*chargedBasisF (r i)) (W*chargedBasisG (r i))
      (chargedWRowsApply κ W r l p)

noncomputable def chargedClearedRowsApply {d q : ℕ} (κ : ℂ) (W N : ℂ[X])
    (r : Fin (q+1)→Fin 2 × Fin d) :
    List (Fin (q+1))→MvPolynomial (Fin (q+1)) ℂ→MvPolynomial (Fin (q+1)) ℂ
  | [],p => p
  | i::l,p => chargedClearedPhysicalRow κ i W N (chargedBasisF (r i)) (chargedBasisG (r i))
      (chargedClearedRowsApply κ W N r l p)

theorem chargedWRowsApply_cross {d q : ℕ} (κ : ℂ) (W : ℂ[X])
    (r : Fin (q+1)→Fin 2 × Fin d) (l : List (Fin (q+1)))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedWRowsApply κ W r l (chargedWCross W*p)=
      chargedWCross W*chargedClearedRowsApply κ W (C (7/2)*W.derivative) r l p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [chargedWRowsApply,chargedClearedRowsApply,ih,chargedRowFG_W_cross]

end FQHEResearch
