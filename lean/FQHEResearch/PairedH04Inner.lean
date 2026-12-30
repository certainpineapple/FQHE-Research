import FQHEResearch.PairedH04Four

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualPartial

open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA08OriginOrder

variable {k : ℕ}

/-- The internal four-electron Vandermonde only. -/
noncomputable def innerFour (k : ℕ) : P (N k) :=
  (X (site k 1)-X (site k 0))*(X (site k 2)-X (site k 0))*(X (site k 3)-X (site k 0))*(X (site k 2)-X (site k 1))*(X (site k 3)-X (site k 1))*(X (site k 3)-X (site k 2))

theorem innerFour_dvd (k : ℕ) : innerFour k ∣ Delta (N k) := by
  let e : Fin 6 → Edge (N k) :=
    ![⟨((site k 0),(site k 1)),by change 0 < 1; decide⟩,⟨((site k 0),(site k 2)),by change 0 < 2; decide⟩,
      ⟨((site k 0),(site k 3)),by change 0 < 3; decide⟩,⟨((site k 1),(site k 2)),by change 1 < 2; decide⟩,
      ⟨((site k 1),(site k 3)),by change 1 < 3; decide⟩,⟨((site k 2),(site k 3)),by change 2 < 3; decide⟩]
  let t : Fin 6 → ℕ × ℕ := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  have ht : ∀ a b, t a = t b → a = b := by unfold t; decide
  have he (a : Fin 6) : ((e a).val.1.val,(e a).val.2.val) = t a := by fin_cases a <;> rfl
  have hi : Function.Injective e := by
    intro a b hab
    apply ht
    rw [← he,← he,hab]
  let E : Fin 6 ↪ Edge (N k) := ⟨e,hi⟩
  have hd := Finset.prod_dvd_prod_of_subset (Finset.univ.map E) Finset.univ
    (fun j => JainDifferencePrime.difference (R:=ℂ) j.val.1 j.val.2) (Finset.subset_univ _)
  rw [Finset.prod_map] at hd
  have hh : (∏ j : Fin 6, JainDifferencePrime.difference (R:=ℂ)
      (E j).val.1 (E j).val.2) = innerFour k := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    unfold innerFour
    simp only [← mul_assoc]
    rfl
  rw [hh] at hd
  exact hd

theorem innerFour_ne (k : ℕ) : innerFour k ≠ 0 := by
  intro hz
  exact Delta_ne _ (zero_dvd_iff.mp (hz ▸ innerFour_dvd k))

theorem innerFour_swap (k : ℕ) :
    rename (Equiv.swap (site k 2) (site k 3)) (innerFour k) = -innerFour k := by
  have h0 : Equiv.swap (site k 2) (site k 3) (site k 0) = (site k 0) :=
    Equiv.swap_apply_of_ne_of_ne ((site_inj k).ne (by decide)) ((site_inj k).ne (by decide))
  have h1 : Equiv.swap (site k 2) (site k 3) (site k 1) = (site k 1) :=
    Equiv.swap_apply_of_ne_of_ne ((site_inj k).ne (by decide)) ((site_inj k).ne (by decide))
  simp only [innerFour,map_mul,map_sub,rename_X,h0,h1,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem innerFour_quotient {p : ℕ} (w : W k p) (hp : 0 < p) :
    ∃ Q : P (N k), particleComplexEquiv (k+2) w.val = innerFour k^(p-1) * Q ∧
      rename (Equiv.swap (site k 2) (site k 3)) Q = Q := by
  letI : NoZeroDivisors (P (N k)) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P (N k)) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  let f := particleComplexEquiv (k+2) w.val
  have hf : AlgebraicZero (k+3) p f := W_le_Zpair k p hp w.prop
  have hd := Delta_dvd_from_relative_pairs (N k) (p-1) f
    (fun a b hab => hf.cluster2 {a,b} a (by simp [hab]) (by simp))
  obtain ⟨Q,hQ⟩ := dvd_trans (pow_dvd_pow_of_dvd (innerFour_dvd k) (p-1)) hd
  refine ⟨Q,hQ,?_⟩
  have he := hf.parity (Equiv.swap (site k 2) (site k 3))
  have he' : (rename (Equiv.swap (site k 2) (site k 3)) (innerFour k))^(p-1) *
      rename (Equiv.swap (site k 2) (site k 3)) Q =
      (((Equiv.Perm.sign (Equiv.swap (site k 2) (site k 3)) : ℤ) : P (N k))^(p-1)) *
        (innerFour k^(p-1)*Q) := by
    simpa only [hQ,map_mul,map_pow] using he
  rw [innerFour_swap k,Equiv.Perm.sign_swap ((site_inj k).ne
    (by decide : (2 : Fin 6) ≠ 3))] at he'
  have h : (-(innerFour k))^(p-1) * rename (Equiv.swap (site k 2) (site k 3)) Q = (-(innerFour k))^(p-1)*Q := by
    rw [he',neg_eq_neg_one_mul (innerFour k),mul_pow,mul_assoc]
    simp
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (innerFour_ne k))) h

end FQHEResearch.PairedH04
