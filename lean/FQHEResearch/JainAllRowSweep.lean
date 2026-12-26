import FQHEResearch.JainRowMonomialAction
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace FQHEResearch.JainAllRowSweep
open FQHEResearch.JainRowDerivativeLoss
open FQHEResearch.JainRowMonomialAction

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
variable (D : V → MvPolynomial V R → MvPolynomial V R) (L : PartialLaws D)

noncomputable def rowSweep (M : R) (r : V → ℕ×Bool) :
    List V → MvPolynomial V R → MvPolynomial V R
  | [],P => P
  | i::l,P => shiftedRowOp D M (r i).1 (r i).2 i (rowSweep M r l P)

include L in
theorem shiftedRowOp_add (M : R) (j : ℕ) (b : Bool) (i : V)
    (P Q : MvPolynomial V R) :
    shiftedRowOp D M j b i (P+Q)=
      shiftedRowOp D M j b i P+shiftedRowOp D M j b i Q := by
  cases b <;> simp [shiftedRowOp,L.add] <;> ring

include L in
theorem shiftedRowOp_C_mul (M : R) (j : ℕ) (b : Bool) (i : V)
    (c : R) (P : MvPolynomial V R) :
    shiftedRowOp D M j b i (MvPolynomial.C c*P)=
      MvPolynomial.C c*shiftedRowOp D M j b i P := by
  cases b <;> simp [shiftedRowOp,L.mul,L.c] <;> ring

include L in
theorem rowSweep_add (M : R) (r : V → ℕ×Bool) (l : List V)
    (P Q : MvPolynomial V R) :
    rowSweep D M r l (P+Q)=rowSweep D M r l P+rowSweep D M r l Q := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [rowSweep,ih,shiftedRowOp_add D L]; rfl

include L in
theorem rowSweep_C_mul (M : R) (r : V → ℕ×Bool) (l : List V)
    (c : R) (P : MvPolynomial V R) :
    rowSweep D M r l (MvPolynomial.C c*P)=MvPolynomial.C c*rowSweep D M r l P := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [rowSweep,ih,shiftedRowOp_C_mul D L]; rfl

include L in
theorem rowSweep_sum {I : Type*} [DecidableEq I] (M : R) (r : V → ℕ×Bool)
    (l : List V) (S : Finset I) (P : I → MvPolynomial V R) :
    rowSweep D M r l (∑ i∈S,P i)=∑ i∈S,rowSweep D M r l (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := rowSweep_C_mul D L M r l 0 (1 : MvPolynomial V R)
    simpa using h
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,rowSweep_add D L,ih,Finset.sum_insert hi]

def outputExponents (r : V → ℕ×Bool) (l : List V) (d : V → ℕ) : V → ℕ :=
  fun j => d j+if j∈l then rowPower (r j).1 (r j).2 else 0

noncomputable def sweepWeight (M : R) (r : V → ℕ×Bool) (l : List V) (d : V → ℕ) : R :=
  (l.map (fun i => rowScalar M (r i).1 (d i) (r i).2)).prod

include L in
/-- Actual composition of physical rows on distinct particle
slots, all shifts and weights exactly the Eq9 product. Because
slots are distinct, every row reads its original input exponent. -/
theorem rowSweep_productTerm (M : R) (r : V → ℕ×Bool) (l : List V)
    (hn : l.Nodup) (d : V → ℕ) (w : R) :
    rowSweep D M r l (productTerm d w)=
      productTerm (outputExponents r l d) (sweepWeight M r l d*w) := by
  induction l with
  | nil =>
    have he : outputExponents r [] d=d := by funext j; simp [outputExponents]
    simp [rowSweep,sweepWeight,he]
  | cons i l ih =>
    have hi : i∉l := (List.nodup_cons.mp hn).1
    have ht := (List.nodup_cons.mp hn).2
    rw [rowSweep,ih ht,rowOp_productTerm D L]
    have he : outputExponents r l d i=d i := by simp [outputExponents,hi]
    rw [he]
    have hupdate :
      Function.update (outputExponents r l d) i
        (d i+rowPower (r i).1 (r i).2)=outputExponents r (i::l) d := by
      funext j
      by_cases hji : j=i
      · subst j
        simp [outputExponents]
      · simp [outputExponents,Function.update_of_ne hji,hji]
    rw [hupdate]
    unfold sweepWeight
    simp [mul_assoc]

def lossCount (a b : V) : List V → ℕ
  | [] => 0
  | i::l => (if i=a∨i=b then 1 else 0)+lossCount a b l

theorem lossCount_eq (a b : V) (hne : a≠b) (l : List V) :
    lossCount a b l=l.count a+l.count b := by
  induction l with
  | nil => simp [lossCount]
  | cons i l ih =>
    rw [lossCount,ih]
    by_cases ha : i=a <;> by_cases hb : i=b
    · exact (hne (ha.symm.trans hb)).elim
    · simp [List.count_cons,ha,hb,hne,Ne.symm hne,beq_iff_eq] <;> omega
    · simp [List.count_cons,ha,hb,hne,Ne.symm hne,beq_iff_eq] <;> omega
    · simp [List.count_cons,ha,hb,hne,Ne.symm hne,beq_iff_eq] <;> omega

theorem lossCount_le_two (a b : V) (hne : a≠b) (l : List V) (hl : l.Nodup) :
    lossCount a b l≤2 := by
  rw [lossCount_eq a b hne]
  have ha := (List.nodup_iff_count_le_one.mp hl) a
  have hb := (List.nodup_iff_count_le_one.mp hl) b
  omega

include L in
/-- Actual complete row composition loses at most one power for
each endpoint operator and preserves it for every outside row. -/
theorem rowSweep_difference_loss (M : R) (r : V → ℕ×Bool) (l : List V)
    (a b : V) (q : ℕ) (P : MvPolynomial V R)
    (hP : ((MvPolynomial.X b : MvPolynomial V R)-MvPolynomial.X a)^q∣P) :
    ((MvPolynomial.X b : MvPolynomial V R)-MvPolynomial.X a)^(q-lossCount a b l)∣
      rowSweep D M r l P := by
  let G : MvPolynomial V R := MvPolynomial.X b-MvPolynomial.X a
  induction l with
  | nil => simpa [rowSweep,lossCount,G] using hP
  | cons i l ih =>
    change G^(q-((if i=a∨i=b then 1 else 0)+lossCount a b l))∣
      shiftedRowOp D M (r i).1 (r i).2 i (rowSweep D M r l P)
    by_cases h : i=a∨i=b
    · rw [if_pos h]
      have he : q-(1+lossCount a b l)=q-lossCount a b l-1 := by omega
      rw [he]
      exact shiftedRowOp_loss D L M (r i).1 (r i).2 i G _ _ ih
    · rw [if_neg h,zero_add]
      have ha : i≠a := fun h' => h (Or.inl h')
      have hb : i≠b := fun h' => h (Or.inr h')
      exact shiftedRowOp_preserve D L M (r i).1 (r i).2 i G _ _
        (derivative_difference_outside D L a b i ha hb) ih

include L in
/-- Physical q-copy Jastrow loses at most TWO powers of any
distinct pair difference under the complete distinct-particle
row composition. -/
theorem rowSweep_difference_loss_two (M : R) (r : V → ℕ×Bool) (l : List V)
    (hn : l.Nodup) (a b : V) (hne : a≠b) (q : ℕ) (P : MvPolynomial V R)
    (hP : ((MvPolynomial.X b : MvPolynomial V R)-MvPolynomial.X a)^q∣P) :
    ((MvPolynomial.X b : MvPolynomial V R)-MvPolynomial.X a)^(q-2)∣
      rowSweep D M r l P := by
  apply dvd_trans _ (rowSweep_difference_loss D L M r l a b q P hP)
  apply pow_dvd_pow
  have h := lossCount_le_two a b hne l hn
  omega

end FQHEResearch.JainAllRowSweep
