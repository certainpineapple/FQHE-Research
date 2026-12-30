import FQHEResearch.JainA09Minimum
import FQHEResearch.JainA08Occupation
import FQHEResearch.JainDifferenceParity
import FQHEResearch.JainA02RelativeSpecialization

/-! Paper I, §27. The order p−2 in the pair row is impossible
for the physical character sign^(p−1). -/

open MvPolynomial
namespace FQHEResearch.JainA09Pair
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeSpecialization
open FQHEResearch.JainDifferenceParity
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA09Minimum

variable {N p : ℕ} {f : P N}

theorem pair_dvd {a b : Fin (N+1)} (hne : a ≠ b)
    (hp : 2 ≤ p) (hf : Statistics p f) (h : f ∈ relativeIdeal a {a,b} (p-2)) :
    diff a b ^ (p-1) ∣ f := by
  apply parity_restore a b hne p hp
  · apply specialization_order_dvd {a,b} a (RingHom.id _) (difference a b) _ f h
    intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · simp [diff]
    · exact dvd_refl _
  · rw [hf,Equiv.Perm.sign_swap hne,show p+1 = p-1+2 by omega,pow_add]
    simp

theorem restore_pair (hf : Statistics p f) (h : AtLeast 2 (p-2) f) :
    AtLeast 2 (p-1) f := by
  intro S hs o ho
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show (S.erase o).card = 1 by
    rw [Finset.card_erase_of_mem ho,hs])
  have he : S = {o,b} := by rw [← hb,Finset.insert_erase ho]
  have hne : o ≠ b := by
    intro hz
    rw [he,hz] at hs
    simp at hs
  have hdiv : diff o b ^ (p-1) ∣ f := by
    by_cases hp : 2 ≤ p
    · exact pair_dvd hne hp hf (by rw [← he]; exact h S hs o ho)
    · rw [show p-1 = 0 by omega,pow_zero]
      exact one_dvd _
  obtain ⟨g,hg⟩ := hdiv
  rw [hg]
  apply Ideal.mul_mem_right
  have hgen : relativeGenerator o S (fun _ : Fin (p-1) => ⟨b,by simp [he]⟩) =
      diff o b ^ (p-1) := by simp [relativeGenerator]
  exact Ideal.subset_span ⟨_,hgen⟩

end FQHEResearch.JainA09Pair
