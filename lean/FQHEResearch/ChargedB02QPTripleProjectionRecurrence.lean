import FQHEResearch.ChargedB02QPTripleTailPreservation
import FQHEResearch.ChargedFullPairRecurrence

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedQPSecondRowsLinear {I : Type*} {q : ℕ}
    (A B C : I→Polynomial ℂ) (r : Fin (q+1)→I) (l : List (Fin (q+1))) :
    MvPolynomial (Fin (q+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ where
  toFun := chargedQPSecondRowsApply A B C r l
  map_add' := chargedQPSecondRowsApply_add A B C r l
  map_smul' := by
    intro c H
    simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
      chargedQPSecondRowsApply_Cmul A B C r l c H

theorem chargedQPSecondRowsApply_sum {I J : Type*} {q : ℕ}
    (A B C : I→Polynomial ℂ) (r : Fin (q+1)→I) (l : List (Fin (q+1)))
    (S : Finset J) (H : J→MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPSecondRowsApply A B C r l (∑ j∈S,H j)=
      ∑ j∈S,chargedQPSecondRowsApply A B C r l (H j) :=
  map_sum (chargedQPSecondRowsLinear A B C r l) H S

theorem chargedQPTripleExtract_Cmul (q : ℕ) (w z : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (MvPolynomial.C z*H)=
      MvPolynomial.C z*chargedTripleExtract q w H := by
  simp only [chargedTripleExtract_eq_jet,chargedTripleJet_Cmul]
  ring

noncomputable def chargedQPTripleExtractLinear (q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+3)) ℂ→ₗ[ℂ]MvPolynomial (Fin q) ℂ where
  toFun := chargedTripleExtract q w
  map_add' := chargedQPTripleExtract_add q w
  map_smul' := by
    intro z H
    simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
      chargedQPTripleExtract_Cmul q w z H

theorem chargedQPTripleExtract_sum {I : Type*} (q : ℕ) (w : ℂ)
    (S : Finset I) (H : I→MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (∑ j∈S,H j)=∑ j∈S,chargedTripleExtract q w (H j) :=
  map_sum (chargedQPTripleExtractLinear q w) H S

private theorem chargedQPTripleCons_one {I : Type*} {q : ℕ}
    (i j k : I) (u : Fin q→I) :
    (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (1 : Fin (q+3))=j := by
  change (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (Fin.succ (0 : Fin (q+2)))=j
  simp only [Fin.cons_succ,Fin.cons_zero]

private theorem chargedQPTripleCons_two {I : Type*} {q : ℕ}
    (i j k : I) (u : Fin q→I) :
    (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (2 : Fin (q+3))=k := by
  change (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (Fin.succ (Fin.succ (0 : Fin (q+1))))=k
  simp only [Fin.cons_succ,Fin.cons_zero]

def chargedQPTripleSuffixEquiv (I : Type*) (q : ℕ) :
    (Fin q→I) × (I×(I×I)) ≃ (Fin (q+3)→I) where
  toFun x := Fin.cons x.2.2.2 (Fin.cons x.2.2.1 (Fin.cons x.2.1 x.1))
  invFun v := (Fin.tail (Fin.tail (Fin.tail v)),(v 2,(v 1,v 0)))
  left_inv x := by rcases x with ⟨u,k,j,i⟩; simp [chargedQPTripleCons_two]
  right_inv v := by
    change Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2) (Fin.tail (Fin.tail (Fin.tail v)))))=v
    have h2 : Fin.cons (v 2) (Fin.tail (Fin.tail (Fin.tail v)))=Fin.tail (Fin.tail v) :=
      Fin.cons_self_tail (Fin.tail (Fin.tail v))
    have h1 : Fin.cons (v 1) (Fin.tail (Fin.tail v))=Fin.tail v :=
      Fin.cons_self_tail (Fin.tail v)
    rw [h2,h1,Fin.cons_self_tail]

theorem chargedQPTripleSuffix_sum {I R : Type*} [Fintype I] [AddCommMonoid R]
    (q : ℕ) (F : (Fin (q+3)→I)→R) :
    (∑ r,F r)=∑ u : Fin q→I,∑ k : I,∑ j : I,∑ i : I,
      F (Fin.cons i (Fin.cons j (Fin.cons k u))) := by
  classical
  calc
    _ = ∑ x : (Fin q→I) × (I×(I×I)),F (chargedQPTripleSuffixEquiv I q x) := by
      symm
      exact Fintype.sum_equiv (chargedQPTripleSuffixEquiv I q) _ _ (fun x=>rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type (fun x=>F (chargedQPTripleSuffixEquiv I q x))]
      apply Finset.sum_congr rfl
      intro u hu
      change (∑ y : I×(I×I),F (Fin.cons y.2.2 (Fin.cons y.2.1 (Fin.cons y.1 u))))=_
      rw [Fintype.sum_prod_type (fun y : I×(I×I)=>F (Fin.cons y.2.2 (Fin.cons y.2.1 (Fin.cons y.1 u))))]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Fintype.sum_prod_type (fun y : I×I=>F (Fin.cons y.2 (Fin.cons y.1 (Fin.cons k u))))]

/-- Exact physical trimer recurrence of the full unrestricted row tensor
sum: extract the head three electrons before all remaining physical
rows. The row-list order comes from their genuine commutation.
No restriction on the number of second-order rows or H is used. -/
theorem chargedQPProjection_triple_recurrence_of_list {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ)
    (l : List (Fin (q+1))) (w : ℂ) (H : MvPolynomial (Fin (q+4)) ℂ) :
    chargedTripleExtract (q+1) w
      (∑ r : Fin (q+4)→I,MvPolynomial.C (T r)*
        chargedQPSecondRowsApply A B C r
          (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)++[0,1,2]) H) =
      ∑ u : Fin (q+1)→I,chargedQPSecondRowsApply A B C u l
        (∑ k : I,∑ j : I,∑ i : I,
          MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
            chargedTripleExtract (q+1) w
              (chargedSecondRowAt 0 (A i) (B i) (C i)
                (chargedSecondRowAt 1 (A j) (B j) (C j)
                  (chargedSecondRowAt 2 (A k) (B k) (C k) H)))) := by
  classical
  simp only [chargedQPTripleExtract_sum,chargedQPTripleExtract_Cmul,
    chargedQPSecondRowsApply_append,chargedQPSecondRowsApply_triple_tail,
    chargedQPSecondRowsApply]
  rw [chargedQPTripleSuffix_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul,
    Fin.cons_zero,Fin.cons_succ,chargedQPTripleCons_one,chargedQPTripleCons_two]

end FQHEResearch
