import FQHEResearch.PairedH01Transfer
import FQHEResearch.PairedH01Tight

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02HighestWeightDegree

variable {m : ℕ} {a b : Fin (m+1)} {S : Finset (Fin (m+1))}

/-- The two adjacent six-electron coefficients of a summand cancel
in the D combination, for arbitrary exponents on the remaining labels. -/
theorem term_cancel (p : ℕ) (hp : 0 < p) (I : Finset (Fin (m+1)))
    (hs : S.card = 2) (ha : a ∉ S) (hb : b ∉ S) (hab : a.val < b.val)
    (d : Fin (m+1) →₀ ℕ) (hd : subsetDegree S d = p-1) (hda : d a = 2*p)
    (hdb : d b = 2*p) :
    coeff (Finsupp.single a 1 + (Finsupp.single b p + d)) (pairTerm p I) +
      ((p:ℂ)+1) * coeff (Finsupp.single b (p+1) + d) (pairTerm p I) = 0 := by
  have hn : a ≠ b := ne_of_lt hab
  let U := insert a (insert b S)
  have hu : subsetDegree U d = 6*p-(p+1) := by
    unfold U subsetDegree
    rw [Finset.sum_insert (by simp [ha,hn]), Finset.sum_insert hb, hda, hdb]
    unfold subsetDegree at hd
    omega
  have hb' (r : ℕ) : subsetDegree S (Finsupp.single b r) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Finsupp.single_apply, show b ≠ i from fun he => hb (he.symm ▸ hi)]
  have hbU (r : ℕ) : subsetDegree U (Finsupp.single b r) = r := by
    unfold subsetDegree
    rw [Finset.sum_eq_single_of_mem b (by simp [U])]
    · simp
    · intro i _ hi
      simp [Finsupp.single_apply, hi.symm]
  by_cases h : (X b-X a)^(p+1) ∣ pairTerm p I
  · obtain ⟨Q,hQ⟩ := h
    have hS := term_triple p hp I (show (insert a S).card = 3 by simp [ha,hs])
    have hT := term_triple p hp I (show (insert b S).card = 3 by simp [hb,hs])
    rw [hQ] at hS hT ⊢
    have haS : a ∈ insert a S := Finset.mem_insert_self _ _
    have hbT : b ∈ insert b S := Finset.mem_insert_self _ _
    have hbS : b ∉ insert a S := by simp [hn.symm,hb]
    have haT : a ∉ insert b S := by simp [hn,ha]
    have hA := remove_edge haS hbS _ hS
    have hB := remove_edge' haT hbT _ hT
    have hda' : subsetDegree (insert a S) d = 3*p-1 := by
      unfold subsetDegree at hd ⊢
      rw [Finset.sum_insert ha,hda]
      omega
    have hdb' : subsetDegree (insert b S) d = 3*p-1 := by
      unfold subsetDegree at hd ⊢
      rw [Finset.sum_insert hb,hdb]
      omega
    rw [edge_second d hA hB hda' hdb' haS hbS haT hbT, edge_first d hA hda' haS hbS]
    ring
  · have hz (e : Fin (m+1) →₀ ℕ) (he : subsetDegree S e = p-1)
        (hf : subsetDegree U e = 6*p) : coeff e (pairTerm p I) = 0 :=
      not_ne_iff.mp (fun hh => h (tight_dvd p hp I hs ha hb hab e hh he hf))
    have h₁ := hz (Finsupp.single a 1 + (Finsupp.single b p + d))
      (by rw [degree_add, degree_single, if_neg ha, degree_add, hb', hd]; omega)
      (by rw [degree_add, degree_single, if_pos (by simp [U]), degree_add, hbU]; omega)
    have h₂ := hz (Finsupp.single b (p+1) + d)
      (by rw [degree_add, hb', hd, zero_add]) (by rw [degree_add,hbU]; omega)
    rw [h₁,h₂,mul_zero,add_zero]

end FQHEResearch.PairedH01
