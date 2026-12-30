import FQHEResearch.PairedH04Inner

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

variable {k p : ℕ}

def firstThree (k : ℕ) : Finset (Fin (N k+1)) := {(site k 0),(site k 1),(site k 2)}

private theorem remove_internal {n c : ℕ} {S : Finset (Fin (n+1))}
    {a b : Fin (n+1)} {G : P n} (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b)
    (r : ℕ) (h : orderAtLeast S c ((X b-X a)^r*G)) : orderAtLeast S (c-r) G := by
  letI : NoZeroDivisors (P n) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  apply order_cancel_factor S c r _ _ _ rfl h (Polynomial.C ((X b-X a)^r))
  · simp [offsetScale,ha,hb]
    rw [← sub_mul,mul_pow,mul_comm]
  · rw [Polynomial.coeff_C_zero]
    exact pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne hn.symm))

/-- After stripping the local difference power the two surviving
variables each carry at least two powers when the first pair is zero. -/
theorem stripped_three (hp : 0 < p) (w : W k p) (Q : P (N k))
    (hQ : particleComplexEquiv (k+2) w.val = innerFour k^(p-1) * Q) :
    orderAtLeast (firstThree k) 2 Q := by
  have hf : AlgebraicZero (k+3) p (particleComplexEquiv (k+2) w.val) := W_le_Zpair k p hp w.prop
  have h0 : (site k 0) ∈ firstThree k := by simp [firstThree]
  have h1 : (site k 1) ∈ firstThree k := by simp [firstThree]
  have h2 : (site k 2) ∈ firstThree k := by simp [firstThree]
  have h3 : (site k 3) ∉ firstThree k := by simp [firstThree,(site_inj k).eq_iff]
  have hs : (firstThree k).card = 3 := by simp [firstThree,(site_inj k).eq_iff]
  have h := relative_to_origin h0 (hf.cluster3 _ _ hs h0)
  rw [hQ] at h
  simp only [innerFour,mul_pow,mul_assoc] at h
  have a := remove_internal h0 h1 ((site_inj k).ne (by decide)) _ h
  have b := remove_internal h0 h2 ((site_inj k).ne (by decide)) _ a
  have c := remove_edge h0 h3 _ b
  have d := remove_internal h1 h2 ((site_inj k).ne (by decide)) _ c
  have e := remove_edge h1 h3 _ d
  have f := remove_edge h2 h3 _ e
  rw [show 3*p-1-(p-1)-(p-1)-(p-1) = 2 by omega] at f
  exact f

theorem edge_next {n c : ℕ} {S : Finset (Fin (n+1))}
    {a b : Fin (n+1)} {G : P n} (d : Fin (n+1) →₀ ℕ)
    (h : orderAtLeast S c G) (hd : subsetDegree S d = c) (ha : a ∈ S) (hb : b ∉ S) (r : ℕ) :
    coeff (Finsupp.single a 1 + (Finsupp.single b r + d)) ((X b-X a)^r*G) =
      coeff (Finsupp.single a 1+d) G - (r:ℂ)*coeff (Finsupp.single b 1+d) G := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : Finsupp.single b (r+1) = Finsupp.single b 1 + Finsupp.single b r := by
      rw [← Finsupp.single_add,Nat.add_comm r 1]
    have h1 : coeff (Finsupp.single a 1 + (Finsupp.single b (r+1) + d))
        (X b * ((X b-X a)^r * G)) =
        coeff (Finsupp.single a 1+d) G - (r:ℂ)*coeff (Finsupp.single b 1+d) G := by
      rw [hs,show Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single b r + d) =
        Finsupp.single b 1 + (Finsupp.single a 1 + (Finsupp.single b r + d)) by ac_rfl,
        coeff_X_mul,ih]
    have h2 : coeff (Finsupp.single a 1 + (Finsupp.single b (r+1) + d))
        (X a * ((X b-X a)^r * G)) = coeff (Finsupp.single b 1+d) G := by
      have hd' : subsetDegree S (Finsupp.single b 1+d) = c := by
        rw [degree_add,hd]
        have hz : subsetDegree S (Finsupp.single b 1) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp [Finsupp.single_apply,show b ≠ i from fun e => hb (e.symm ▸ hi)]
        rw [hz,zero_add]
      rw [coeff_X_mul,show Finsupp.single b (r+1)+d =
        Finsupp.single b r + (Finsupp.single b 1+d) by rw [← add_assoc,← Finsupp.single_add],
        edge_first _ h hd' ha hb r]
    rw [pow_succ',mul_assoc,sub_mul,coeff_sub,h1,h2]
    push_cast
    ring

end FQHEResearch.PairedH04
