import FQHEResearch.ChargedB02PowerPeel

namespace FQHEResearch.PowerQP
open MvPolynomial

noncomputable def trimers (p n : ℕ) :
    (h : ℕ) → (Fin h → ℂ) →
      (MvPolynomial (Fin (n+3*h+1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
  | 0,_ => LinearMap.id
  | h+1,z => (trimers p n h (Fin.tail z)).comp (trimerRead p (n+3*h+1) (z 0))

noncomputable def allTrimers (p : ℕ) :
    (h : ℕ) → (Fin (h+1) → ℂ) →
      (MvPolynomial (Fin (2+3*h+1)) ℂ →ₗ[ℂ] MvPolynomial (Fin 0) ℂ)
  | 0,z => trimerRead p 0 (z 0)
  | h+1,z => (allTrimers p h (Fin.tail z)).comp (trimerRead p (2+3*h+1) (z 0))

theorem trimer_deficit (p : ℕ) (hp : 1 ≤ p) {I : Type*} [Fintype I]
    (A B C : I→Polynomial ℂ) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (n h : ℕ) (z : Fin h→ℂ) :
    Deficit p A B C high h (chargedQPTrimerList n h) (trimers p n h z) := by
  induction h with
  | zero =>
    intro T _ hT H
    have hz : T=0 := by
      funext r
      exact hT r (Nat.zero_le _)
    rw [hz,chargedQPProjectOnList_zeroTensor,map_zero]
  | succ h ih =>
    rw [chargedQPTrimerList,trimers]
    exact (ih (Fin.tail z)).step hp hL (z 0)

theorem all_deficit (p : ℕ) (hp : 1 ≤ p) {I : Type*} [Fintype I]
    (A B C : I→Polynomial ℂ) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (h : ℕ) (z : Fin (h+1)→ℂ) :
    Deficit p A B C high (h+1) (chargedQPTrimerList 2 h) (allTrimers p h z) := by
  induction h with
  | zero =>
    intro T hAlt hT H
    exact terminal_deficient p hp A B C high hL T hAlt hT (z 0) H
  | succ h ih =>
    rw [chargedQPTrimerList,allTrimers]
    exact (ih (Fin.tail z)).step hp hL (z 0)

noncomputable def trimerWeight (p : ℕ) :
    (h : ℕ) → (Fin h→ℂ) → Polynomial ℂ → Polynomial ℂ
  | 0,_,W => W
  | h+1,z,W => trimerWeight p h (Fin.tail z) (W*(Polynomial.X-Polynomial.C (z 0))^(3*p))

noncomputable def trimerScalar (p : ℕ) :
    (h : ℕ) → (Fin h→ℂ) → Polynomial ℂ → ℂ
  | 0,_,_ => 1
  | h+1,z,W => alpha p*(W.eval (z 0))^3*
      trimerScalar p h (Fin.tail z) (W*(Polynomial.X-Polynomial.C (z 0))^(3*p))

theorem trimer_physical (p : ℕ) (hp : 1 ≤ p) {I : Type*} [Fintype I]
    (A B C : I→Polynomial ℂ) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (n h : ℕ) (z : Fin h→ℂ)
    (T : (Fin (n+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h→T r=0) (W : Polynomial ℂ) :
    trimers p n h z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList n h)
        (chargedQPWeight (n+3*h+1) W*chargedVandermonde^p))=
      MvPolynomial.C (trimerScalar p h z W)*
        chargedQPProjectOnList A B C (chargedQPTrimerChain (trimerA p A B) B C high n h z T) (List.finRange (n+1))
          (chargedQPWeight (n+1) (trimerWeight p h z W)*chargedVandermonde^p) := by
  induction h generalizing W with
  | zero =>
    simp only [trimers,chargedQPTrimerList,LinearMap.id_apply,
      trimerScalar,chargedQPTrimerChain,trimerWeight,map_one,one_mul]
  | succ h ih =>
    refine Eq.trans ((trimer_deficit p hp A B C high hL n h (Fin.tail z)).weighted hp hL T hAlt hT (z 0) W) ?_
    let U : (Fin (n+3*h+1)→I)→ℂ := fun u=>
      chargedQPTrimerContraction (chargedQPLowLabels I high) (chargedQPHighLabels I high) T u (trimerA p A B) B C (z 0)
    let V := W*(Polynomial.X-Polynomial.C (z 0))^(3*p)
    have ha : chargedTensorAlt U := chargedQPTrimerContraction_alt _ _ T hAlt (trimerA p A B) B C (z 0)
    have hc : ∀ r,chargedQPTupleHighCount high r≠h→U r=0 :=
      chargedQPTrimerContraction_count high h T hT (trimerA p A B) B C (z 0)
    have he := ih (Fin.tail z) U ha hc V
    change MvPolynomial.C (alpha p*(W.eval (z 0))^3)*
      trimers p n h (Fin.tail z)
        (chargedQPProjectOnList A B C U (chargedQPTrimerList n h)
          (chargedQPWeight (n+3*h+1) V*chargedVandermonde^p))=_
    rw [he]
    simp only [trimerScalar,chargedQPTrimerChain,trimerWeight,map_mul]
    dsimp only [U,V]
    simp only [mul_assoc]

theorem all_physical (p : ℕ) (hp : 1 ≤ p) {I : Type*} [Fintype I]
    (A B C : I→Polynomial ℂ) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (h : ℕ) (z : Fin (h+1)→ℂ)
    (T : (Fin (2+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h+1→T r=0) (W : Polynomial ℂ) :
    allTrimers p h z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList 2 h)
        (chargedQPWeight (2+3*h+1) W*chargedVandermonde^p))=
      MvPolynomial.C (trimerScalar p (h+1) z W*chargedQPAllTrimerChain (trimerA p A B) B C high h z T) := by
  classical
  induction h generalizing W with
  | zero =>
    rw [trimerScalar,trimerScalar,mul_one]
    exact terminal_weighted p hp A B C high hL T hAlt hT (z 0) W
  | succ h ih =>
    refine Eq.trans ((all_deficit p hp A B C high hL h (Fin.tail z)).weighted hp hL T hAlt hT (z 0) W) ?_
    let U : (Fin (2+3*h+1)→I)→ℂ := fun u=>
      chargedQPTrimerContraction (chargedQPLowLabels I high) (chargedQPHighLabels I high) T u (trimerA p A B) B C (z 0)
    let V := W*(Polynomial.X-Polynomial.C (z 0))^(3*p)
    have ha : chargedTensorAlt U := chargedQPTrimerContraction_alt _ _ T hAlt (trimerA p A B) B C (z 0)
    have hc : ∀ r,chargedQPTupleHighCount high r≠h+1→U r=0 :=
      chargedQPTrimerContraction_count high (h+1) T hT (trimerA p A B) B C (z 0)
    have he := ih (Fin.tail z) U ha hc V
    change MvPolynomial.C (alpha p*(W.eval (z 0))^3)*
      allTrimers p h (Fin.tail z)
        (chargedQPProjectOnList A B C U (chargedQPTrimerList 2 h)
          (chargedQPWeight (2+3*h+1) V*chargedVandermonde^p))=_
    rw [he]
    simp only [trimerScalar,chargedQPAllTrimerChain,map_mul]
    dsimp only [U,V]
    ring

end FQHEResearch.PowerQP
