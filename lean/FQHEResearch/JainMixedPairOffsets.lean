import FQHEResearch.JainPairPowerRemultiply
import FQHEResearch.JainProjectedCoefficient

open scoped BigOperators
namespace FQHEResearch.JainMixedPairOffsets
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainPairActualRemultiply
open FQHEResearch.JainPairPowerRemultiply
open FQHEResearch.JainProjectedCoefficient

/-- Local pair exponents after removing the common cross-pair
monomial. A=first allowed early exponent, B=matching late exponent
at R. S raises early by one and lowers late by one. -/
noncomputable def wordExponent {n : ℕ}
    (A B offset : Fin n → ℕ) (s : Fin n → Bool) : Exponent n :=
  exponentVector (fun i =>
    if i.2 then B i.1+offset i.1-(if s i.1 then 1 else 0)
    else A i.1+(if s i.1 then 1 else 0))

theorem wordExponent_update {n : ℕ} (A B offset : Fin n → ℕ)
    (s : Fin n → Bool) (i : Fin n) (t : ℕ) (hB : s i=true → 1≤B i) :
    wordExponent A B (Function.update offset i t) s =
      laterShift (i,true) t (wordExponent A B (Function.update offset i 0) s) := by
  classical
  have hB' : (if s i then 1 else 0)≤B i := by
    cases hs : s i
    · simp [hs]
    · simpa [hs] using hB hs
  ext c
  rcases c with ⟨j,b⟩
  change (if b then B j+Function.update offset i t j-(if s j then 1 else 0)
    else A j+(if s j then 1 else 0)) =
    Finsupp.single (i,true) t (j,b)+
    (if b then B j+Function.update offset i 0 j-(if s j then 1 else 0)
      else A j+(if s j then 1 else 0))
  by_cases hji : j=i
  · subst j
    cases b <;> cases hs : s i <;> simp [hs,Finsupp.single_apply] at hB' ⊢ <;> omega
  · have hn (c : Bool) : (j,c)≠(i,true) := by intro h; exact hji (congrArg Prod.fst h)
    cases b <;> simp [Function.update_of_ne hji,Finsupp.single_apply,hn _,Ne.symm (hn _)]

theorem wordExponent_switch {n : ℕ} (A B offset : Fin n → ℕ)
    (s : Fin n → Bool) (i : Fin n) (hB : 1≤B i) (hs : s i=true) :
    Finsupp.single (i,true) 1+wordExponent A B offset s =
      Finsupp.single (i,false) 1+wordExponent A B offset (Function.update s i false) := by
  classical
  ext c
  rcases c with ⟨j,b⟩
  change Finsupp.single (i,true) 1 (j,b)+
    (if b then B j+offset j-(if s j then 1 else 0) else A j+(if s j then 1 else 0)) =
    Finsupp.single (i,false) 1 (j,b)+
    (if b then B j+offset j-(if Function.update s i false j then 1 else 0)
      else A j+(if Function.update s i false j then 1 else 0))
  by_cases hji : j=i
  · subst j
    cases b <;> simp [hs,Finsupp.single_apply] <;> omega
  · have hn (c d : Bool) : (j,c)≠(i,d) := by intro h; exact hji (congrArg Prod.fst h)
    cases b <;> simp [Function.update_of_ne hji,Finsupp.single_apply,hn _ _,Ne.symm (hn _ _)]

noncomputable def wordPairProduct {n : ℕ} (offset : Fin n → ℕ) : Poly n :=
  ∏ i, pairDifference (i,false) (i,true)^(offset i)

noncomputable def restPairs {n : ℕ} (offset : Fin n → ℕ) (i : Fin n) : Poly n :=
  ∏ j ∈ Finset.univ.erase i, pairDifference (j,false) (j,true)^(offset j)

theorem wordPairProduct_update {n : ℕ} (offset : Fin n → ℕ) (i : Fin n) (t : ℕ) :
    wordPairProduct (Function.update offset i t)=
      pairDifference (i,false) (i,true)^t*restPairs offset i := by
  classical
  unfold wordPairProduct restPairs
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem restPairs_bound {n : ℕ} (P : Poly n) (offset : Fin n → ℕ) (i j : Fin n) (r : ℕ)
    (h : earlyPowerBound P (j,false) r) :
    earlyPowerBound (restPairs offset i*P) (j,false) r := by
  classical
  unfold restPairs
  generalize Finset.univ.erase i=S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,mul_assoc]
    exact earlyBound_pow _ (a,false) (a,true) (j,false) r (offset a) ih

noncomputable def mixedCoeff {n : ℕ}
    (P : Poly n) (A B offset : Fin n → ℕ) (s : Fin n → Bool) : ℝ :=
  MvPolynomial.coeff (wordExponent A B offset s) (wordPairProduct offset*P)

/-- THE local update identity on the global actual multivariate
coefficient, with every other pair present as an actual factor.
Writing new and old exponents p,q, the global word coefficient
changes by (q-p) times its variant with this S replaced by R. -/
theorem mixedCoeff_update {n : ℕ}
    (P : Poly n) (A B offset : Fin n → ℕ) (s : Fin n → Bool)
    (i : Fin n) (p q : ℕ) (hB : s i=true → 1≤B i)
    (hA : earlyPowerBound P (i,false) (A i)) :
    mixedCoeff P A B (Function.update offset i p) s =
      mixedCoeff P A B (Function.update offset i q) s+
        if s i then ((q : ℝ)-(p : ℝ))*
          mixedCoeff P A B (Function.update offset i q) (Function.update s i false)
        else 0 := by
  classical
  let Q := restPairs offset i*P
  have hQ : earlyPowerBound Q (i,false) (A i) := restPairs_bound P offset i i _ hA
  unfold mixedCoeff
  simp_rw [wordPairProduct_update,mul_assoc]
  rw [wordExponent_update A B offset s i p hB,
    wordExponent_update A B offset s i q hB,
    wordExponent_update A B offset (Function.update s i false) i q (by simp)]
  change MvPolynomial.coeff (laterShift (i,true) p (wordExponent A B (Function.update offset i 0) s))
    (pairDifference (i,false) (i,true)^p*Q) = _
  cases hs : s i
  · simp only [hs,Bool.false_eq_true,if_false,add_zero]
    let R := wordExponent A B (Function.update offset i 0) s
    have hR : R (i,false)=A i := by simp [R,wordExponent,hs,exponentVector]
    exact (R_power_remultiply Q _ _ (by intro h; exact Bool.false_ne_true (congrArg Prod.snd h)) _ p hQ R hR).trans
      (R_power_remultiply Q _ _ (by intro h; exact Bool.false_ne_true (congrArg Prod.snd h)) _ q hQ R hR).symm
  · simp only [hs,if_pos rfl]
    let R := wordExponent A B (Function.update offset i 0) (Function.update s i false)
    let S := wordExponent A B (Function.update offset i 0) s
    have hR : R (i,false)=A i := by simp [R,wordExponent,exponentVector]
    have hswitch : Finsupp.single (i,true) 1+S=Finsupp.single (i,false) 1+R :=
      wordExponent_switch A B _ s i (hB hs) hs
    exact (actual_pair_change Q _ _ (by intro h; exact Bool.false_ne_true (congrArg Prod.snd h)) _ p q hQ R S hR hswitch).2

end FQHEResearch.JainMixedPairOffsets
