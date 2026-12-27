import FQHEResearch.ChargedB02QPWeightedGroupFactor

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedSecondRowAt_add {q : ℕ} (i : Fin (q+1))
    (A B C : ℂ[X]) (H K : MvPolynomial (Fin (q+1)) ℂ) :
    chargedSecondRowAt i A B C (H+K)=
      chargedSecondRowAt i A B C H+chargedSecondRowAt i A B C K := by
  simp only [chargedSecondRowAt,chargedRowAt,chargedPartial_add]
  ring

/-- Actual second-order row operators on different electrons commute.
No generic operator commutation assumption is added. -/
theorem chargedSecondRowAt_commute {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (A B C D E F : ℂ[X]) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedSecondRowAt i A B C (chargedSecondRowAt j D E F H)=
      chargedSecondRowAt j D E F (chargedSecondRowAt i A B C H) := by
  simp only [chargedSecondRowAt,chargedRowAt,chargedPartial_add,chargedPartial_mul,
    chargedPartial_lift_other i j (Ne.symm hne),chargedPartial_lift_other j i hne,
    zero_mul,zero_add,chargedPartial_commute i j]
  ring

/-- The ordered product in the actual Slater expansion, with arbitrary
three-component row labels and any list of electron coordinates. -/
noncomputable def chargedQPSecondRowsApply {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+1)→I) :
    List (Fin (q+1))→MvPolynomial (Fin (q+1)) ℂ→MvPolynomial (Fin (q+1)) ℂ
  | [],H=>H
  | i::l,H=>chargedSecondRowAt i (A (r i)) (B (r i)) (C (r i))
      (chargedQPSecondRowsApply A B C r l H)

theorem chargedQPSecondRowsApply_add {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+1)→I) (l : List (Fin (q+1)))
    (H K : MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPSecondRowsApply A B C r l (H+K)=
      chargedQPSecondRowsApply A B C r l H+chargedQPSecondRowsApply A B C r l K := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedQPSecondRowsApply,ih,chargedSecondRowAt_add]

theorem chargedQPSecondRowsApply_Cmul {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+1)→I) (l : List (Fin (q+1)))
    (z : ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPSecondRowsApply A B C r l (MvPolynomial.C z*H)=
      MvPolynomial.C z*chargedQPSecondRowsApply A B C r l H := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedQPSecondRowsApply,ih,chargedSecondRowAt_Cmul]

theorem chargedQPSecondRowsApply_append {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+1)→I) (l k : List (Fin (q+1)))
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPSecondRowsApply A B C r (l++k) H=
      chargedQPSecondRowsApply A B C r l (chargedQPSecondRowsApply A B C r k H) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,chargedQPSecondRowsApply,ih]

theorem chargedQPSecondRowsApply_pair_tail {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+3)→I) (l : List (Fin (q+1))) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairReduction (q+1) w
      (chargedQPSecondRowsApply A B C r (l.map (fun i : Fin (q+1)=>i.succ.succ)) H)=
      chargedQPSecondRowsApply A B C (fun i=>r i.succ.succ) l (chargedPairReduction (q+1) w H) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,chargedQPSecondRowsApply,chargedPairReduction_secondRowAt_tail,ih]

theorem chargedQPSecondRowsApply_triple_tail {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+4)→I) (l : List (Fin (q+1))) (w : ℂ)
    (H : MvPolynomial (Fin (q+4)) ℂ) :
    chargedTripleExtract (q+1) w
      (chargedQPSecondRowsApply A B C r (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)) H)=
      chargedQPSecondRowsApply A B C (fun i=>r i.succ.succ.succ) l (chargedTripleExtract (q+1) w H) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,chargedQPSecondRowsApply,chargedTripleExtract_secondRowAt_tail,ih]

end FQHEResearch
