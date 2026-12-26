import Mathlib.Algebra.MvPolynomial.CommRing
import FQHEResearch.FiniteMvPolynomialDomain
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

open MvPolynomial
namespace FQHEResearch.JainDifferencePrime

variable {R : Type*} [Field R]

/-- Put variable b in slot zero using actual renaming and split
it as an ordinary polynomial over all the other variables. -/
noncomputable def splitAt {m : ℕ} (b : Fin (m+1)) :
    MvPolynomial (Fin (m+1)) R ≃+* Polynomial (MvPolynomial (Fin m) R) :=
  (MvPolynomial.renameEquiv R (Equiv.swap 0 b)).toRingEquiv.trans
    (MvPolynomial.finSuccEquiv R m).toRingEquiv

noncomputable def difference {m : ℕ} (a b : Fin (m+1)) : MvPolynomial (Fin (m+1)) R :=
  (MvPolynomial.X b : MvPolynomial (Fin (m+1)) R) - (MvPolynomial.X a : MvPolynomial (Fin (m+1)) R)

theorem splitAt_difference {m : ℕ} (a b : Fin (m+1)) (hne : a≠b) :
    ∃ j : Fin m,
      splitAt (R:=R) b (difference (R:=R) a b)=
        (Polynomial.X : Polynomial (MvPolynomial (Fin m) R))-Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin m) R) := by
  have hn : (Equiv.swap (0 : Fin (m+1)) b) a≠0 := by
    intro he
    apply hne
    apply (Equiv.swap (0 : Fin (m+1)) b).injective
    simpa using he
  let i := (Equiv.swap (0 : Fin (m+1)) b) a
  have hi : i.val≠0 := fun h => hn (Fin.ext h)
  let j : Fin m := ⟨i.val-1,by have hlt:=i.isLt; omega⟩
  have hj : j.succ=i := by
    apply Fin.ext
    change i.val-1+1=i.val
    omega
  refine ⟨j,?_⟩
  unfold splitAt difference
  simp [MvPolynomial.renameEquiv_apply,MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ,← hj,i]

/-- Transport primeness through an actual ring equivalence. -/
theorem prime_of_map_prime {S T : Type*} [CommRing S] [CommRing T]
    (e : S ≃+* T) (p : S) (h : Prime (e p)) : Prime p := by
  refine ⟨?_,?_,?_⟩
  · intro hzero
    exact h.ne_zero (by simp [hzero])
  · intro hu
    exact h.not_unit (hu.map e.toMonoidHom)
  · intro a b hab
    obtain ⟨c,hc⟩ := hab
    have he : e p ∣ e a*e b := ⟨e c,by rw [← map_mul,hc,map_mul]⟩
    rcases h.dvd_or_dvd he with ha|hb
    · obtain ⟨v,hv⟩ := ha
      exact Or.inl ⟨e.symm v,e.injective (by rw [map_mul,e.apply_symm_apply]; exact hv)⟩
    · obtain ⟨v,hv⟩ := hb
      exact Or.inr ⟨e.symm v,e.injective (by rw [map_mul,e.apply_symm_apply]; exact hv)⟩

/-- Actual variable difference is prime in the multivariate
polynomial ring, via monic univariate linear factor, not assumed
coprime or irreducible. -/
theorem difference_prime {m : ℕ} (a b : Fin (m+1)) (hne : a≠b) :
    Prime (difference (R:=R) a b) := by
  obtain ⟨j,hj⟩ := splitAt_difference (R:=R) a b hne
  apply prime_of_map_prime (splitAt b)
  rw [hj]
  letI : NoZeroDivisors (MvPolynomial (Fin m) R) := FQHEResearch.finiteMvPolynomial_noZeroDivisors R m
  letI : IsDomain (MvPolynomial (Fin m) R) := by
    first
    | exact (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
    | exact (isDomain_iff_noZeroDivisors_and_nontrivial).2 ⟨inferInstance,inferInstance⟩
  exact Polynomial.prime_X_sub_C _

/-- Rename b into a, retaining other electronic variables. -/
def collapse {m : ℕ} (a b : Fin (m+1)) (i : Fin (m+1)) : Fin (m+1) :=
  if i=b then a else i

theorem collapse_difference {m : ℕ} (a b : Fin (m+1)) :
    MvPolynomial.rename (collapse a b) (difference (R:=R) a b)=0 := by
  classical
  by_cases h : a=b <;> simp [collapse,difference,h]

/-- Distinct unordered pair differences are not divisible by each
other. This uses actual collapsing evaluation and nonzero
difference of distinct coordinate generators. -/
theorem distinct_difference_not_dvd {m : ℕ} (a b c d : Fin (m+1))
    (hab : a≠b) (hcd : c≠d) (hordered : ¬ (a=c∧b=d)) (hreverse : ¬ (a=d∧b=c)) :
    ¬ difference (R:=R) a b ∣ difference (R:=R) c d := by
  classical
  intro h
  obtain ⟨Q,hQ⟩ := h
  have hz := congrArg (MvPolynomial.rename (collapse a b)) hQ
  rw [map_mul,collapse_difference,zero_mul] at hz
  have he : collapse a b c≠collapse a b d := by
    intro hEq
    by_cases hc : c=b <;> by_cases hd : d=b
    · exact hcd (hc.trans hd.symm)
    · have hca : a=d := by simpa [collapse,hc,hd] using hEq
      exact hreverse ⟨hca,hc.symm⟩
    · have hca : c=a := by simpa [collapse,hc,hd] using hEq
      exact hordered ⟨hca.symm,hd.symm⟩
    · exact hcd (by simpa [collapse,hc,hd] using hEq)
  unfold difference at hz
  simp only [map_sub,MvPolynomial.rename_X,sub_eq_zero] at hz
  exact he (MvPolynomial.X_injective hz.symm)

end FQHEResearch.JainDifferencePrime
