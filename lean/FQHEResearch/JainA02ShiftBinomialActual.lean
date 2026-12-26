import FQHEResearch.JainA02SupportSymmetry
import FQHEResearch.JainA02BinomialVanishing

open MvPolynomial Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02ShiftBinomialActual
open FQHEResearch.JainA02GroupShift
open FQHEResearch.JainA02SupportSymmetry
open FQHEResearch.JainA02BinomialVanishing
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

/-- Actual common coefficient for support size j, choosing a
representative only of the finite class. No choice of physical
polynomial or expansion coefficients is postulated. -/
noncomputable def weightByCard (P : MvPolynomial I K) (r j : ℕ) : K := by
  classical
  exact if h : ∃ T : Finset I,T.card=j then supportWeight P r (Classical.choose h) else 0

theorem supportWeight_eq_weightByCard (P : MvPolynomial I K)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (r : ℕ) (T : Finset I) :
    supportWeight P r T=weightByCard P r T.card := by
  classical
  unfold weightByCard
  have h : ∃ S : Finset I,S.card=T.card := ⟨T,rfl⟩
  rw [dif_pos h]
  exact symmetric_weight_same_card P hP r T _ (Classical.choose_spec h).symm

/-- Actual coefficient formula from the full centered symmetric
polynomial, not a polynomial-of-u assumption. The cardinal-binomial
weights arise by counting all subsets of S of exact size j. -/
theorem actual_shift_binomial (P : MvPolynomial I K)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (S : Finset I) (r : ℕ) :
    (selectShift S P).coeff r=
      ∑ j : Fin (r+1),(S.card.choose j.val:K)*weightByCard P r j.val := by
  classical
  rw [shift_coeff_support]
  have hterm (T : Finset I) :
      supportWeight P r T=∑ j : Fin (r+1),
        if T.card=j.val then weightByCard P r j.val else 0 := by
    by_cases h : T.card≤r
    · let j : Fin (r+1) := ⟨T.card,by omega⟩
      rw [Finset.sum_eq_single j]
      · simp [j,supportWeight_eq_weightByCard P hP]
      · intro i _ hi
        have hn : T.card≠i.val := by
          intro he
          apply hi
          apply Fin.ext
          exact he.symm
        simp [hn]
      · exact fun h=>False.elim (h (Finset.mem_univ j))
    · rw [supportWeight_large P r T (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.isLt
      have hn : T.card≠j.val := by omega
      simp [hn]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  have he : S.powerset.filter (fun T=>T.card=j.val)=S.powersetCard j.val := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [he,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]

/-- Eq15 first multiplicity conclusion in the literal physical
group-shift polynomial: the centered polynomial is symmetric,
and each more-dominant partition specialization is identically
zero. Then shifting any B-member group has no coefficient below
2B. The dominance verification is a separate combinatorial lemma. -/
theorem actual_low_order_shift_zero (A B : ℕ) (hAB : B≤A)
    (P : MvPolynomial I K)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (forbidden : ∀ u∈forbiddenSplits A B,∃ S : Finset I,S.card=u ∧ selectShift S P=0)
    (S : Finset I) (r : ℕ) (hr : r<2*B) :
    (selectShift S P).coeff r=0 := by
  classical
  let c : Fin (r+1)→K := fun j=>weightByCard P r j.val
  have hz : ∀ u∈forbiddenSplits A B,∑ j : Fin (r+1),(u.choose j.val:K)*c j=0 := by
    intro u hu
    obtain ⟨T,hT,hzero⟩ := forbidden u hu
    have he := actual_shift_binomial P hP T r
    rw [hzero,Polynomial.coeff_zero,hT] at he
    exact he.symm
  have hh := low_order_shift_zero A B r hAB hr c hz S.card
  rw [actual_shift_binomial P hP S r]
  exact hh

/-- Vanishing low coefficients gives actual divisibility by
the common shift t^(2B), as required for exterior group factor. -/
theorem actual_low_order_shift_dvd (A B : ℕ) (hAB : B≤A)
    (P : MvPolynomial I K)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (forbidden : ∀ u∈forbiddenSplits A B,∃ S : Finset I,S.card=u ∧ selectShift S P=0)
    (S : Finset I) : (Polynomial.X : K[X])^(2*B)∣selectShift S P := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro r hr
  exact actual_low_order_shift_zero A B hAB P hP forbidden S r hr

end FQHEResearch.JainA02ShiftBinomialActual
