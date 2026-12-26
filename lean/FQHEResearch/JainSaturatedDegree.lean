import FQHEResearch.JainPrefixSaturation
import FQHEResearch.JainRowSaturation
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace FQHEResearch.JainSaturatedDegree
open FQHEResearch.JainPrefixSaturation
open FQHEResearch.JainRowSaturation

/-- The total degree of the pair at position i in Eq. (7), increased
by two because shiftedRow is the physical row displacement plus one
per particle. The first fixed pair has indices (0,p-1). -/
def rootPairAdjusted (p i : ℕ) : ℕ :=
  if i=0 then p-1+2
  else ((2*p+1)*i-1)+((2*p+1)*i+p)+2

theorem rootPairAdjusted_formula (p i : ℕ) (hp : 1≤p) :
    rootPairAdjusted p i = 2*(2*p+1)*i+p+1 := by
  by_cases hi : i=0
  · subst i
    simp [rootPairAdjusted] <;> omega
  · have hpos : 1≤(2*p+1)*i := by
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hi))
    simp only [rootPairAdjusted, if_neg hi]
    rw [mul_assoc]
    omega

def rootAdjusted (p j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, rootPairAdjusted p i

private theorem sum_range_even_succ (f : ℕ → ℕ) (j : ℕ) :
    (∑ i ∈ Finset.range (2*(j+1)),f i) =
      (∑ i ∈ Finset.range (2*j),f i)+f (2*j)+f (2*j+1) := by
  rw [show 2*(j+1)=2*j+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]

/-- Every even root prefix degree equals the sum of the q independent
Vandermonde minima and the sorted shifted row minimum. -/
theorem rootAdjusted_minimum (p j : ℕ) (hp : 1≤p) :
    rootAdjusted p j =
      p*(∑ i ∈ Finset.range (2*j),i)+
        ∑ i ∈ Finset.range (2*j),shiftedRow i := by
  induction j with
  | zero => simp [rootAdjusted]
  | succ j ih =>
    unfold rootAdjusted at ih ⊢
    rw [Finset.sum_range_succ,rootPairAdjusted_formula p j hp,
      sum_range_even_succ (fun i => i) j,sum_range_even_succ shiftedRow j,ih]
    have h0 : shiftedRow (2*j)=j := by unfold shiftedRow; omega
    have h1 : shiftedRow (2*j+1)=j+1 := by unfold shiftedRow; omega
    rw [h0,h1]
    ring

/-- Consequently any term with a root-prefix total must saturate
both minima separately. F describes the actual prefix exponent sets
of the individual Vandermonde copies; S describes the selected
distinct Slater row labels. No identity for their sums is assumed
except the displayed fixed electronic prefix degree. -/
theorem rootAdjusted_forces_saturation (p j : ℕ) (hp : 1≤p)
    (F : Fin p → Finset ℕ) (S : Finset ℕ)
    (hF : ∀ f,(F f).card=2*j) (hS : S.card=2*j)
    (hroot : (∑ f : Fin p, ∑ i ∈ F f,i)+
      (∑ i ∈ S,shiftedRow i)=rootAdjusted p j) :
    (∀ f,F f=Finset.range (2*j)) ∧
      (∑ i ∈ Finset.range (2*j),shiftedRow i) =
        (∑ i ∈ S,shiftedRow i) := by
  have hmin (f : Fin p) :
      (∑ i ∈ Finset.range (2*j),i) ≤ (∑ i ∈ F f,i) :=
    (minimum_exponents (F f) _ (hF f)).1
  have hminF : (∑ _f : Fin p, ∑ i ∈ Finset.range (2*j),i) ≤
      (∑ f : Fin p, ∑ i ∈ F f,i) :=
    Finset.sum_le_sum (fun f _ => hmin f)
  have hminS := (cutoff_swap shiftedRow shiftedRow_monotone S (2*j) hS).1
  have hc : (∑ _f : Fin p, ∑ i ∈ Finset.range (2*j),i) =
      p*(∑ i ∈ Finset.range (2*j),i) := by simp
  have hdegree := rootAdjusted_minimum p j hp
  have hEqF : (∑ f : Fin p, ∑ i ∈ F f,i) =
      (∑ _f : Fin p, ∑ i ∈ Finset.range (2*j),i) := by omega
  have hEqS : (∑ i ∈ Finset.range (2*j),shiftedRow i)=
      (∑ i ∈ S,shiftedRow i) := by omega
  exact ⟨all_minimal_of_total F hF hEqF,hEqS⟩

/-- Actual permutation row and Vandermonde prefix sets, not merely
arbitrary abstract sets, satisfy the same conclusion. -/
theorem rootAdjusted_permutations {N p j : ℕ} (hp : 1≤p) (hk : 2*j≤N)
    (π : Fin p → Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin N))
    (hroot : (∑ f : Fin p, ∑ i : Fin (2*j), (π f (Fin.castLE hk i)).val)+
      (∑ i ∈ exponentPrefix σ (2*j) hk,shiftedRow i)=rootAdjusted p j) :
    (∀ f,exponentPrefix (π f) (2*j) hk=Finset.range (2*j)) ∧
      (∑ i ∈ Finset.range (2*j),shiftedRow i)=
        (∑ i ∈ exponentPrefix σ (2*j) hk,shiftedRow i) := by
  apply rootAdjusted_forces_saturation p j hp
  · intro f
    exact exponentPrefix_card (π f) (2*j) hk
  · exact exponentPrefix_card σ (2*j) hk
  · simpa only [← exponentPrefix_sum] using hroot

end FQHEResearch.JainSaturatedDegree
