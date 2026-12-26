import FQHEResearch.JainA02LinearDivision
import FQHEResearch.JainA02CanonicalPairs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02ResidualDimension
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FirstPairPhysical
open FQHEResearch.JainA02FirstPairResidual
open FQHEResearch.JainA02LinearDivision
open FQHEResearch.JainA02CanonicalPairs
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02CompactPairing
open FQHEResearch.JainA02CompactEq14
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02ResidualDetector
open FQHEResearch.JainA02Eq15Product

theorem Eq14_factor_nonzero (k s : ℕ) : Eq14GroupedFactor k s≠0 := by
  classical
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  have he : (∏ e : Edge14 k s,difference14 e^(power14 e))=Eq14GroupedFactor k s := by
    unfold Eq14GroupedFactor
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp [difference14,power14,endpoints14,endpoints]
  rw [← he]
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  exact pow_ne_zero _ ((generic_diff_prime _ _ (endpoints14_ne e)).ne_zero)

/-- Fixed linear detector for each possible h. The physical
state is not used in selecting a pair assignment, quotient
extension or canonical detector exponent. -/
theorem layer_detector_exists (N n h : ℕ) (hN : N+1=2*n)
    (hn : 1≤n) (hh : h≤n) :
    ∃ L : P N→ₗ[ℂ]ℂ,∀ (P₀ : P N),FirstResidual n P₀→
      ∀ ρ : Fin (N+1)→Fin (N+1),
      validPairing ρ→MvPolynomial.rename ρ P₀≠0→
      (∀ τ,validPairing τ→MvPolynomial.rename τ P₀≠0→pairCount τ≤pairCount ρ)→
      pairCount ρ=n-h→L P₀≠0 := by
  classical
  let k:=n-h
  by_cases hE : ∃ ρ : Fin (N+1)→Fin (N+1),validPairing ρ∧pairCount ρ=k
  · obtain ⟨τ,hτ,hk⟩ := hE
    have hcount := pairing_count_total τ hτ
    rw [hk,Fintype.card_fin] at hcount
    have hs : singleCount τ=2*h := by unfold k at hcount; omega
    let f := compactMap τ hτ k (2*h) hk hs
    letI : NoZeroDivisors (RPoly k (2*h)) := rpoly_noZeroDivisors k (2*h)
    obtain ⟨D,hD⟩ := exists_linear_division (Eq14GroupedFactor k (2*h)) (Eq14_factor_nonzero k (2*h))
    let L := (residualDetector k h).comp (D.comp (MvPolynomial.rename f).toLinearMap)
    refine ⟨L,?_⟩
    intro P₀ hP ρ hρ hnon hmax hρk
    have hsame : pairCount ρ=pairCount τ := hρk.trans hk.symm
    have hnτ := (equal_pair_count_nonzero P₀ hP.sym ρ τ hρ hτ hsame).mp hnon
    have hmaxτ (g : Fin (N+1)→Fin (N+1)) (hg : validPairing g) (hgn : MvPolynomial.rename g P₀≠0) :
        pairCount g≤pairCount τ := by rw [← hsame]; exact hmax g hg hgn
    obtain ⟨T,hT,hF,hcontract⟩ := compact_max_residual_contract hn (by unfold k; omega)
      τ hτ hk hs P₀ hP hnτ hmaxτ
    change residualDetector k h (D (MvPolynomial.rename f P₀))≠0
    rw [hF,hD]
    exact residualDetector_nonzero T hcontract hT
  · refine ⟨0,?_⟩
    intro P₀ hP ρ hρ hn hmax hk
    exact False.elim (hE ⟨ρ,hρ,hk⟩)

/-- Actual post-Delta physical candidate space as a linear
subspace, with the exact original local ideal and degree
conditions and no dimension assumption. -/
noncomputable def firstResidualSpace (N n : ℕ) (hN : N+1=2*n) : Submodule ℂ (P N) where
  carrier := {P₀ | FirstResidual n P₀}
  zero_mem' := by
    refine ⟨hN,?_,?_,?_,?_,?_⟩
    · intro σ; simp
    · intro i; simp
    · intro S o hS ho; exact Ideal.zero_mem _
    · intro S o hS ho; exact Ideal.zero_mem _
    · intro S o hS ho; exact Ideal.zero_mem _
  add_mem' := by
    intro P Q hP hQ
    refine ⟨hN,?_,?_,?_,?_,?_⟩
    · intro σ; rw [map_add,hP.sym,hQ.sym]
    · intro i; exact le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (hP.degree i) (hQ.degree i))
    · intro S o hS ho; exact Ideal.add_mem _ (hP.cluster3 S o hS ho) (hQ.cluster3 S o hS ho)
    · intro S o hS ho; exact Ideal.add_mem _ (hP.cluster4 S o hS ho) (hQ.cluster4 S o hS ho)
    · intro S o hS ho; exact Ideal.add_mem _ (hP.cluster5 S o hS ho) (hQ.cluster5 S o hS ho)
  smul_mem' := by
    intro r P hP
    change FirstResidual n (r • P)
    rw [Algebra.smul_def]
    change FirstResidual n (MvPolynomial.C r*P)
    refine ⟨hN,?_,?_,?_,?_,?_⟩
    · intro σ; rw [map_mul,MvPolynomial.rename_C,hP.sym]
    · intro i
      have he := MvPolynomial.degreeOf_mul_le i (MvPolynomial.C r) P
      rw [MvPolynomial.degreeOf_C,zero_add] at he
      exact le_trans he (hP.degree i)
    · intro S o hS ho; exact Ideal.mul_mem_left _ _ (hP.cluster3 S o hS ho)
    · intro S o hS ho; exact Ideal.mul_mem_left _ _ (hP.cluster4 S o hS ho)
    · intro S o hS ho; exact Ideal.mul_mem_left _ _ (hP.cluster5 S o hS ho)

/-- The d=⌊(n+1)/2⌋ fixed original layer detectors separate
every nonzero vector of the true residual-constraint space.
A nonzero vector chooses an actual maximal pairing; exact
Eq14 conditions force h≤⌊(n−1)/2⌋, so its corresponding
detector is among these d maps. -/
theorem original_residual_injection (N n : ℕ) (hN : N+1=2*n) (hn : 1≤n) :
    ∃ L : firstResidualSpace N n hN→ₗ[ℂ](Fin ((n+1)/2)→ℂ), Function.Injective L := by
  classical
  let d:=(n+1)/2
  let W:=firstResidualSpace N n hN
  have hex (i : Fin d) := layer_detector_exists N n i.val hN hn (by have hi:=i.isLt; dsimp [d] at hi; omega)
  let ℓ : Fin d→P N→ₗ[ℂ]ℂ := fun i=>Classical.choose (hex i)
  have hℓ (i : Fin d) := Classical.choose_spec (hex i)
  let L : W→ₗ[ℂ](Fin d→ℂ) := LinearMap.pi (fun i=>(ℓ i).comp W.subtype)
  refine ⟨L,?_⟩
  intro f g hfg
  by_contra hnfg
  let z : W:=f-g
  have hzne : z.val≠0 := by
    intro hz
    apply hnfg
    have hz' : z=0 := Subtype.ext hz
    exact sub_eq_zero.mp hz'
  have hz : FirstResidual n z.val := z.prop
  obtain ⟨ρ,hρ,hnρ,hmax⟩ := maximal_pairing_exists z.val hzne
  let k:=pairCount ρ
  have ht := pairing_count_total ρ hρ
  rw [Fintype.card_fin] at ht
  have hk : k≤n := by unfold k; omega
  let h:=n-k
  have hs : singleCount ρ=2*h := by unfold h k; omega
  obtain ⟨T,hTne,hF,hcontract⟩ := compact_max_residual_contract hn
    (show n=k+h by unfold h; omega) ρ hρ rfl hs z.val hz hnρ hmax
  have hhi : h<d := by
    have ha:=hcontract.allowed
    dsimp [d,h] at *
    omega
  let i : Fin d := ⟨h,hhi⟩
  have hdetect := hℓ i z.val hz ρ hρ hnρ hmax (by dsimp [i,h,k]; omega)
  have hzL : L z=0 := by change L (f-g)=0; rw [map_sub,hfg,sub_self]
  have hh := congrFun hzL i
  change ℓ i z.val=0 at hh
  exact hdetect hh

/-- Original A02 full polynomial space upper bound, without
assuming A03 six-body rank or Eq4 parameter realization.
This is the exact finite-dimensional conclusion for the
post-Delta physical residual space. -/
theorem original_residual_finrank_bound (N n : ℕ) (hN : N+1=2*n) (hn : 1≤n) :
    Module.finrank ℂ (firstResidualSpace N n hN)≤(n+1)/2 := by
  obtain ⟨L,hL⟩ := original_residual_injection N n hN hn
  letI : FiniteDimensional ℂ (firstResidualSpace N n hN) :=
    FiniteDimensional.of_injective L hL
  have h := LinearMap.finrank_le_finrank_of_injective hL
  simpa [Module.finrank_pi_fintype] using h

end FQHEResearch.JainA02ResidualDimension
