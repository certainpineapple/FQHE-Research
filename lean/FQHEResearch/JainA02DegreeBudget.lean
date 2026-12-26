import FQHEResearch.JainA02Eq14Factors
import Mathlib.Algebra.MvPolynomial.Degrees

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02DegreeBudget
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA02Eq14Factors
variable {K : Type*} [Field K]

/-- Exact one-variable degree additivity for nonzero actual
multivariate polynomial products. Reuses the existing splitAt
equivalence, reducing to the ordinary polynomial domain. -/
theorem degree_mul_exact {m : ℕ} (i : Fin (m+1))
    (P Q : MvPolynomial (Fin (m+1)) K) (hP : P≠0) (hQ : Q≠0) :
    MvPolynomial.degreeOf i (P*Q)=MvPolynomial.degreeOf i P+MvPolynomial.degreeOf i Q := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin m) K) := FQHEResearch.finiteMvPolynomial_noZeroDivisors K _
  have hdeg (F : MvPolynomial (Fin (m+1)) K) :
      (splitAt (R:=K) i F).natDegree=MvPolynomial.degreeOf i F := by
    unfold splitAt
    change (MvPolynomial.finSuccEquiv K m (MvPolynomial.rename (Equiv.swap 0 i) F)).natDegree=_
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have h : MvPolynomial.degreeOf ((Equiv.swap (0:Fin (m+1)) i) i) (MvPolynomial.rename (Equiv.swap 0 i) F)=MvPolynomial.degreeOf i F := MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0:Fin (m+1)) i).injective i
    simpa using h
  rw [← hdeg,← hdeg,← hdeg,map_mul,Polynomial.natDegree_mul]
  · exact fun h=>hP ((splitAt (R:=K) i).injective (by simpa using h))
  · exact fun h=>hQ ((splitAt (R:=K) i).injective (by simpa using h))

theorem degree_pow_exact {m : ℕ} (i : Fin (m+1)) (P : MvPolynomial (Fin (m+1)) K)
    (hP : P≠0) (k : ℕ) : MvPolynomial.degreeOf i (P^k)=k*MvPolynomial.degreeOf i P := by
  letI : NoZeroDivisors (MvPolynomial (Fin (m+1)) K) := FQHEResearch.finiteMvPolynomial_noZeroDivisors K _
  induction k with
  | zero =>
    rw [pow_zero,zero_mul,show (1 : MvPolynomial (Fin (m+1)) K)=C (1:K) from (map_one (C : K→+*MvPolynomial (Fin (m+1)) K)).symm,MvPolynomial.degreeOf_C]
  | succ k ih => rw [pow_succ,degree_mul_exact i _ _ (pow_ne_zero _ hP) hP,ih,Nat.succ_mul]

/-- Exact coordinate degree of a difference. At the two
incident coordinates it is one; all other coordinates zero. -/
theorem difference_degree {m : ℕ} (i a b : Fin (m+1)) (hab : a≠b) :
    MvPolynomial.degreeOf i (difference (R:=K) a b)=if i=a∨i=b then 1 else 0 := by
  classical
  obtain ⟨j,hj⟩ := splitAt_difference (R:=K) a b hab
  have hdeg (F : MvPolynomial (Fin (m+1)) K) :
      (splitAt (R:=K) i F).natDegree=MvPolynomial.degreeOf i F := by
    unfold splitAt
    change (MvPolynomial.finSuccEquiv K m (MvPolynomial.rename (Equiv.swap 0 i) F)).natDegree=_
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have h : MvPolynomial.degreeOf ((Equiv.swap (0:Fin (m+1)) i) i) (MvPolynomial.rename (Equiv.swap 0 i) F)=MvPolynomial.degreeOf i F := MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0:Fin (m+1)) i).injective i
    simpa using h
  rw [← hdeg]
  by_cases hi : i=b
  · subst i
    rw [hj]
    simp
  · by_cases ha : i=a
    · subst i
      obtain ⟨z,hz⟩ := splitAt_difference (R:=K) b a hab.symm
      have he : difference (R:=K) a b= -difference b a := by unfold difference; ring
      rw [he,map_neg,hz,Polynomial.natDegree_neg]
      simp [Polynomial.natDegree_X_sub_C]
    · rw [if_neg (fun h=>h.elim ha hi)]
      unfold splitAt difference
      have h1 : (Equiv.swap (0:Fin (m+1)) i) a≠0 := by
        intro h
        apply ha
        exact ((Equiv.swap (0:Fin (m+1)) i).injective (by simpa using h)).symm
      have h2 : (Equiv.swap (0:Fin (m+1)) i) b≠0 := by
        intro h
        apply hi
        exact ((Equiv.swap (0:Fin (m+1)) i).injective (by simpa using h)).symm
      let j1 : Fin m := ⟨((Equiv.swap (0:Fin (m+1)) i) a).val-1,by
        have hn:=((Equiv.swap (0:Fin (m+1)) i) a).isLt
        have h := fun h=>h1 (Fin.ext h)
        omega⟩
      let j2 : Fin m := ⟨((Equiv.swap (0:Fin (m+1)) i) b).val-1,by
        have hn:=((Equiv.swap (0:Fin (m+1)) i) b).isLt
        have h := fun h=>h2 (Fin.ext h)
        omega⟩
      have hj1 : j1.succ=(Equiv.swap (0:Fin (m+1)) i) a := by
        apply Fin.ext
        change ((Equiv.swap (0:Fin (m+1)) i) a).val-1+1=((Equiv.swap (0:Fin (m+1)) i) a).val
        have hh : ((Equiv.swap (0:Fin (m+1)) i) a).val≠0:=fun hz=>h1 (Fin.ext hz)
        omega
      have hj2 : j2.succ=(Equiv.swap (0:Fin (m+1)) i) b := by
        apply Fin.ext
        change ((Equiv.swap (0:Fin (m+1)) i) b).val-1+1=((Equiv.swap (0:Fin (m+1)) i) b).val
        have hh : ((Equiv.swap (0:Fin (m+1)) i) b).val≠0:=fun hz=>h2 (Fin.ext hz)
        omega
      change (MvPolynomial.finSuccEquiv K m (MvPolynomial.rename (Equiv.swap 0 i) (X b-X a))).natDegree=0
      simp only [map_sub,MvPolynomial.rename_X]
      rw [← hj1,← hj2,MvPolynomial.finSuccEquiv_X_succ,MvPolynomial.finSuccEquiv_X_succ,← Polynomial.C_sub,Polynomial.natDegree_C]

/-- The literal Eq14 factor's coordinate degree is the sum
of the exact incident edge multiplicities. -/
theorem Eq14_factor_degree (m k : ℕ) (i : Fin (m+1)) :
    MvPolynomial.degreeOf i (Eq14Factor m k)=
      ∑ e : Edge m,if i=e.val.1∨i=e.val.2 then Eq14Power k e else 0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin (m+1)) ℂ) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have hne (e : Edge m) : e.val.1≠e.val.2 := by
    intro h; have he:=e.prop; rw [h] at he; omega
  have hp (e : Edge m) : difference (R:=ℂ) e.val.1 e.val.2≠0 :=
    (difference_prime _ _ (hne e)).ne_zero
  unfold Eq14Factor
  have h (T : Finset (Edge m)) :
      MvPolynomial.degreeOf i (∏ e∈T,(difference (R:=ℂ) e.val.1 e.val.2)^(Eq14Power k e))=
        ∑ e∈T,if i=e.val.1∨i=e.val.2 then Eq14Power k e else 0 := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.sum_empty]
      rw [show (1 : MvPolynomial (Fin (m+1)) ℂ)=C (1:ℂ) from (map_one (C : ℂ→+*MvPolynomial (Fin (m+1)) ℂ)).symm,MvPolynomial.degreeOf_C]
    | @insert e T he ih =>
      rw [Finset.prod_insert he,Finset.sum_insert he,degree_mul_exact i _ _
        (pow_ne_zero _ (hp e)) (Finset.prod_ne_zero_iff.mpr (fun j _=>pow_ne_zero _ (hp j))),
        degree_pow_exact i _ (hp e),difference_degree i _ _ (hne e),ih]
      split_ifs <;> simp
  exact h Finset.univ

/-- Arithmetic degree deductions exactly as original Eq14:
pair-center has upper 6n−6 and known factor cost 6(k−1)+4h;
singleton upper 3n−3 and cost 2k+2(2h−1). A surviving
nonzero restriction forces the singleton budget nonnegative. -/
theorem residual_center_budget (n k h g : ℕ) (hn : n=k+h) (hk : 1≤k)
    (hh : 6*(k-1)+4*h+g≤6*n-6) : g≤2*h := by omega

theorem residual_singleton_budget (n k h g : ℕ) (hn : n=k+h) (hh : 0<h)
    (hb : 2*k+2*(2*h-1)+g≤3*n-3) : h+1≤k ∧ g≤k-h-1 := by omega

end FQHEResearch.JainA02DegreeBudget
