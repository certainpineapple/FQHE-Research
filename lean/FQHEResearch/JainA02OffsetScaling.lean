import FQHEResearch.JainA02RelativeOrderExact
import FQHEResearch.JainA02FiveResidualCancel
import FQHEResearch.JainPrimePowersProduct
import Mathlib.Algebra.Polynomial.Div

open MvPolynomial Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact

/-- Actual homogeneous scaling of all relative offset variables.
The coefficient ring retains the offset variables themselves,
so no cancellation between different monomials is hidden. -/
noncomputable def offsetScale {N : ℕ} (S : Finset (Fin (N+1))) : P N→+*Polynomial (P N) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i=>if i∈S then Polynomial.C (MvPolynomial.X i)*Polynomial.X
      else Polynomial.C (MvPolynomial.X i))

theorem offsetScale_monomial {N : ℕ} (S : Finset (Fin (N+1))) (d : Fin (N+1)→₀ℕ) (r : ℂ) :
    offsetScale S (MvPolynomial.monomial d r)=
      Polynomial.C (MvPolynomial.monomial d r)*Polynomial.X^(subsetDegree S d) := by
  classical
  unfold offsetScale
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype]
  · have he (i : Fin (N+1)) :
        (if i∈S then Polynomial.C (MvPolynomial.X (R:=ℂ) i)*Polynomial.X else Polynomial.C (MvPolynomial.X (R:=ℂ) i))^d i=
          (Polynomial.C (MvPolynomial.X (R:=ℂ) i))^d i*Polynomial.X^(if i∈S then d i else 0) := by
      by_cases hi : i∈S <;> simp [hi,mul_pow]
    simp_rw [he]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    have hprod : (∏ x : Fin (N+1), Polynomial.C (MvPolynomial.X (R:=ℂ) x)^d x)=
        Polynomial.C (∏ x : Fin (N+1),(MvPolynomial.X (R:=ℂ) x)^d x) := by
      simp only [map_prod,map_pow]
    rw [← mul_assoc,hprod]
    change (Polynomial.C (MvPolynomial.C r)*Polynomial.C (∏ x : Fin (N+1),(MvPolynomial.X (R:=ℂ) x)^d x)) *
        Polynomial.X ^ subsetDegree S d = _
    rw [← map_mul]
    congr 1
    rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype]
    simp
  · simp

/-- Extracting the coefficient of t^r in the scaled polynomial
retains exactly original monomials with relative degree r. -/
theorem scale_coeff_coeff {N : ℕ} (S : Finset (Fin (N+1))) (f : P N)
    (r : ℕ) (d : Fin (N+1)→₀ℕ) :
    MvPolynomial.coeff d ((offsetScale S f).coeff r)=
      if subsetDegree S d=r then MvPolynomial.coeff d f else 0 := by
  classical
  have he : f=∑ e∈f.support,MvPolynomial.monomial e (MvPolynomial.coeff e f) := MvPolynomial.as_sum f
  nth_rewrite 1 [he]
  simp only [map_sum,Polynomial.finset_sum_coeff,offsetScale_monomial,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · by_cases h : subsetDegree S d=r
    · simp [h,MvPolynomial.coeff_monomial]
    · simp [h,Ne.symm h,MvPolynomial.coeff_monomial]
  · intro e _ hne
    by_cases h : subsetDegree S e=r
    · simp [h,hne,Ne.symm hne,MvPolynomial.coeff_monomial]
    · simp [h,Ne.symm h,hne,Ne.symm hne,MvPolynomial.coeff_monomial]
  · intro hn
    have hz : MvPolynomial.coeff d f=0 := not_ne_iff.mp
      (fun h=>hn (MvPolynomial.mem_support_iff.mpr h))
    simp [hz]

/-- Exact centered coefficient order iff actual univariate
common-scale variable power divides the physical scaling. -/
theorem order_iff_scale_dvd {N : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (f : P N) :
    orderAtLeast S c f↔(Polynomial.X : Polynomial (P N))^c∣offsetScale S f := by
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h r hr
    ext d
    rw [scale_coeff_coeff,MvPolynomial.coeff_zero]
    split_ifs with hd
    · by_contra hn
      have he:=h d hn
      omega
    · rfl
  · intro h d hd
    by_contra hn
    have hr : subsetDegree S d<c := by omega
    have he := h _ hr
    have hh := congrArg (MvPolynomial.coeff d) he
    rw [scale_coeff_coeff,if_pos rfl,MvPolynomial.coeff_zero] at hh
    exact hd hh

theorem scale_eval_one {N : ℕ} (S : Finset (Fin (N+1))) (f : P N) :
    (offsetScale S f).eval 1=f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c=>simp [offsetScale]
  | add F G hF hG=>simp [map_add,Polynomial.eval_add,hF,hG]
  | mul_X F i hF=>
    rw [map_mul,Polynomial.eval_mul,hF]
    by_cases hi : i∈S <;> simp [offsetScale,hi]

/-- Exact relative-order quotient cancellation once the common
factor's scale minimum is certified. Division occurs only in
the actual domain; the remaining order is not stipulated. -/
theorem order_cancel_factor {N : ℕ} (S : Finset (Fin (N+1))) (c r : ℕ)
    (F G Q : P N) (hF : F=G*Q)
    (hO : orderAtLeast S c F)
    (L : Polynomial (P N)) (hG : offsetScale S G=Polynomial.X^r*L)
    (hL : L.coeff 0≠0) :
    orderAtLeast S (c-r) Q := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P N) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  rw [order_iff_scale_dvd] at hO ⊢
  by_cases hcr : c≤r
  · simp [Nat.sub_eq_zero_of_le hcr]
  · have hc : c=r+(c-r) := by omega
    rw [hF,map_mul,hG] at hO
    rw [hc,pow_add] at hO
    obtain ⟨A,hA⟩ := hO
    have he : (Polynomial.X : Polynomial (P N))^r*(L*offsetScale S Q)=
        Polynomial.X^r*(Polynomial.X^(c-r)*A) := by rw [← mul_assoc,hA,mul_assoc]
    have hX : (Polynomial.X : Polynomial (P N))≠0 := Polynomial.X_ne_zero
    have hd : (Polynomial.X : Polynomial (P N))^(c-r)∣L*offsetScale S Q :=
      ⟨A,mul_left_cancel₀ (pow_ne_zero _ hX) he⟩
    have hn : ¬(Polynomial.X : Polynomial (P N))∣L := by
      intro h
      have hz := Polynomial.X_dvd_iff.mp h
      exact hL hz
    exact FQHEResearch.JainPrimePowersProduct.prime_power_cancel _ _ _ _ Polynomial.prime_X hn hd

end FQHEResearch.JainA02OffsetScaling
