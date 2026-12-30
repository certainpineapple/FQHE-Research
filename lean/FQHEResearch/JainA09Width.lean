import FQHEResearch.JainA09Cap
import FQHEResearch.JainA09Divisibility

/-! Paper I, §27. A product of independent center differences
uses up weight range on both sides of a particle partition. -/

open MvPolynomial
namespace FQHEResearch.JainA09Width
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA09Cap
open FQHEResearch.JainA09Slice
open FQHEResearch.JainA09Divisibility

variable {N M a b c : ℕ} {S T U : Finset (Fin (N+1))} {o : Fin (N+1)}

def Band (U : Finset (Fin (N+1))) (a c : ℕ) (f : P N) : Prop :=
  ∀ d, coeff d f ≠ 0 → a ≤ subsetDegree U d ∧ subsetDegree U d + a ≤ c

theorem relative_band (ho : o ∈ S) (f : FluxSpace N M) (hf : f.val ∈ relativeIdeal o S a) :
    Band S a (S.card*M) f.val := by
  apply (support_center_iff (T:=S) (o:=o) (S:=S) (fun _ hi => iff_of_true hi ho)
    f.val (fun r => a ≤ r ∧ r + a ≤ S.card*M)).mp
  intro d hd
  have hl := relativeIdeal_order _ _ _ hf d hd
  exact ⟨by rw [split_degree ho]; omega, relative_upper ho f hf d hd⟩

theorem Band.center {f : P N} (h : Band U a c f) (he : ∀ i ∈ S, i ∈ U ↔ o ∈ U) :
    Band U a c (centerMap S o f) :=
  (support_center_iff he f (fun r => a ≤ r ∧ r+a ≤ c)).mpr h

theorem Band.cut {f : P N} (h : Band U a c f) (T : Finset (Fin (N+1))) (r : ℕ) :
    Band U a c (slice T r f) :=
  fun d hd => h d (slice_support hd).2

open Polynomial in
theorem width_bound {f : P N} (hn : f ≠ 0) (h : Band U a c f)
    (hs : ∀ i ∈ T, i ∈ U ↔ o ∉ U) (hf : (∏ i ∈ T, diff o i ^ b) ∣ f) :
    T.card*b + 2*a ≤ c := by
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P N) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2
    ⟨inferInstance,inferInstance⟩
  let F := ∏ i ∈ T, diff o i ^ b
  obtain ⟨Q,hQ⟩ := hf
  have hne : offsetScale U f ≠ 0 := by
    intro hz
    apply hn
    rw [← scale_eval_one U f,hz,Polynomial.eval_zero]
  have hd : (offsetScale U f).natDegree + a ≤ c := by
    by_contra hlt
    apply leadingCoeff_ne_zero.mpr hne
    change slice U (offsetScale U f).natDegree f = 0
    ext d
    rw [MvPolynomial.coeff_zero]
    by_contra he
    obtain ⟨heq,hcd⟩ := slice_support he
    have := (h d hcd).2
    omega
  obtain ⟨hdeg,hc⟩ := factor_width hs b
  have hmin : orderAtLeast U a f := fun d hh => (h d hh).1
  have hq := order_cancel_factor U a 0 f F Q hQ hmin (offsetScale U F)
    (by rw [pow_zero,one_mul]) hc
  rw [hQ,map_mul] at hne hd
  obtain ⟨hf0,hq0⟩ := mul_ne_zero_iff.mp hne
  rw [natDegree_mul hf0 hq0,hdeg] at hd
  rw [Nat.sub_zero,order_iff_scale_dvd] at hq
  have ht := natDegree_le_of_dvd hq hq0
  rw [natDegree_X_pow] at ht
  omega

end FQHEResearch.JainA09Width
