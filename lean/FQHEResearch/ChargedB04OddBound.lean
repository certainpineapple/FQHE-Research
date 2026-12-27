import FQHEResearch.ChargedB04Groups
import FQHEResearch.JainA05PairResidual

/-! Paper III, B04. Even without choosing a highest weight, no
nonzero symmetric quotient has all coordinate degrees ≤ 3n−2. -/

open MvPolynomial
namespace FQHEResearch.ChargedB04OddBound
open FQHEResearch.ChargedB04Groups
open FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA05PairMap
open FQHEResearch.JainA05PairResidual
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02CompactEq14Degree
open FQHEResearch.JainA02Eq15Degree

theorem quotient_zero {n : ℕ} (hn : 1 ≤ n) (Q : P (2*n)) (hQ : Residual Q)
    (hdeg : ∀ i, degreeOf i Q ≤ 3*n-2) : Q = 0 := by
  classical
  by_contra hne
  obtain ⟨ρ,hρ,hF,hmax⟩ := maximal_pairing_exists Q hne
  have ht := pairing_count_total ρ hρ
  rw [Fintype.card_fin] at ht
  let k := pairCount ρ
  let h := n - k
  have hnk : n = k+h := by unfold h k; omega
  have hs : singleCount ρ = 2*h+1 := by unfold h k; omega
  have hf := compact_paired ρ hρ (show pairCount ρ = k from rfl) hs
  obtain ⟨hc,hz⟩ := paired_degree hf hdeg
  obtain ⟨hG,T,hT,he,hsym,hfive⟩ := maximal_factorization ρ hρ
    (show pairCount ρ = k from rfl) hs hQ hF hmax
  have hneG : Eq14GroupedFactor k (2*h+1) ≠ 0 := fun hz => hG (by rw [he,hz,zero_mul])
  refine odd_impossible T hT hsym hfive ?_ ?_
  · intro i
    have hi := i.isLt
    have hb := hc i
    rw [he,generic_degree_mul _ _ _ hneG hT,Eq14_center_exact_degree] at hb
    omega
  · intro t
    have hb := hz t
    rw [he,generic_degree_mul _ _ _ hneG hT,Eq14_singleton_exact_degree] at hb
    omega

/-- The flux argument is uniform in p, including p = 1 where
the Vandermonde quotient leaves the input unchanged. -/
theorem local_zero {n p M : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hM : M ≤ (2*p+1)*n-2) {f : P (2*n)} (hf : f ∈ K (2*n) p)
    (hdeg : ∀ i, degreeOf i f ≤ M) : f = 0 := by
  obtain ⟨Q,he,hQ⟩ := K_division hp hf
  suffices Q = 0 by rw [he,this,mul_zero]
  by_contra hne
  apply hne
  apply quotient_zero hn Q hQ
  intro i
  have hb := hdeg i
  rw [quotient_degree he hne] at hb
  have hr : (2*p+1)*n = (p-1)*(2*n) + 3*n := by
    calc
      _ = (2*(p-1+1)+1)*n := by rw [Nat.sub_add_cancel hp]
      _ = _ := by ring
  rw [hr] at hM
  omega

end FQHEResearch.ChargedB04OddBound
