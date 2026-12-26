import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Powerset

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02GroupShift
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Actual group-shift specialization of an expanded polynomial:
variables in a selected subset become the same t, all others
become 0. R contains the common center and all spectator variables.
No coefficient interpolation is assumed. -/
noncomputable def selectShift (S : Finset I) :
    MvPolynomial I R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i=>if i∈S then Polynomial.X else 0)

def total (d : I→₀ℕ) : ℕ := ∑ i,d i

theorem shiftMonomial (S : Finset I) (d : I→₀ℕ) (c : R) :
    selectShift S (MvPolynomial.monomial d c)=
      if d.support⊆S then Polynomial.C c*Polynomial.X^(total d) else 0 := by
  classical
  unfold selectShift
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype]
  · by_cases h : d.support⊆S
    · rw [if_pos h]
      congr 1
      unfold total
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈S
      · simp [hi]
      · have hz : d i=0 := by
          by_contra hn
          exact hi (h (Finsupp.mem_support_iff.mpr hn))
        simp [hi,hz]
    · rw [if_neg h]
      obtain ⟨i,hi,his⟩ := Finset.not_subset.mp h
      have hdi : d i≠0 := Finsupp.mem_support_iff.mp hi
      have hp : (∏ j : I,(if j∈S then (Polynomial.X : Polynomial R) else 0)^d j)=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [his,zero_pow hdi]
      rw [hp,mul_zero]
  · simp

/-- The true coefficient of t^r is the sum of exactly those
monomials whose support lies in S and total degree equals r. -/
theorem shift_coeff (S : Finset I) (P : MvPolynomial I R) (r : ℕ) :
    (selectShift S P).coeff r=
      ∑ d∈P.support,if d.support⊆S ∧ total d=r then MvPolynomial.coeff d P else 0 := by
  classical
  have he : P=∑ d∈P.support,MvPolynomial.monomial d (MvPolynomial.coeff d P) := by
    ext d
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he
      simp [he,Ne.symm he]
    · intro hn
      have hz : MvPolynomial.coeff d P=0 := not_ne_iff.mp
        (fun h=>hn (MvPolynomial.mem_support_iff.mpr h))
      simp [hz]
  nth_rewrite 1 [he]
  simp only [map_sum,Polynomial.finset_sum_coeff,shiftMonomial]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hs : d.support⊆S
  · rw [if_pos hs]
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hs,eq_comm]
  · simp [hs]

/-- A degree-r monomial has at most r distinct variables. This
is the algebraic reason why the shift coefficient depends on
subset size via a polynomial of degree at most r. -/
theorem support_card_le_total (d : I→₀ℕ) : d.support.card≤total d := by
  classical
  calc
    d.support.card = ∑ _i∈d.support,1 := by simp
    _ ≤ ∑ i∈d.support,d i := Finset.sum_le_sum (fun i hi=>Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    _ ≤ ∑ i : I,d i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>Nat.zero_le _)
    _ = total d := rfl

/-- Actual coefficient weight of monomials of degree r with
exact support T; this is what becomes a single constant for
all T of the same size under physical symmetry. -/
noncomputable def supportWeight (P : MvPolynomial I R) (r : ℕ) (T : Finset I) : R :=
  ∑ d∈P.support,if d.support=T ∧ total d=r then MvPolynomial.coeff d P else 0

theorem supportWeight_large (P : MvPolynomial I R) (r : ℕ) (T : Finset I)
    (h : r<T.card) : supportWeight P r T=0 := by
  classical
  unfold supportWeight
  apply Finset.sum_eq_zero
  intro d _
  rw [if_neg]
  intro hd
  have hh := support_card_le_total d
  rw [hd.1,hd.2] at hh
  omega

/-- Exact regrouping by actual monomial support, before using
symmetry. This is the physical coefficient expansion underlying
the maximal partition argument. -/
theorem shift_coeff_support (S : Finset I) (P : MvPolynomial I R) (r : ℕ) :
    (selectShift S P).coeff r=∑ T∈S.powerset,supportWeight P r T := by
  classical
  rw [shift_coeff]
  unfold supportWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hs : d.support⊆S
  · have hm : d.support∈S.powerset := Finset.mem_powerset.mpr hs
    rw [Finset.sum_eq_single d.support]
    · simp [hs]
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun h=>False.elim (h hm)
  · rw [if_neg (fun h=>hs h.1)]
    symm
    apply Finset.sum_eq_zero
    intro T hT
    rw [if_neg]
    intro h
    exact hs (h.1.symm ▸ Finset.mem_powerset.mp hT)

end FQHEResearch.JainA02GroupShift
