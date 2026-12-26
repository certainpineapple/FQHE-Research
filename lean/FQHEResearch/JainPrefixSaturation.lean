import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FQHEResearch.JainPrefixSaturation

/-- A k-element subset of natural exponent labels has a unique
minimum-weight choice: the first k labels. This is the combinatorial
saturation used for each Vandermonde copy in Paper I (11), lines133,
171 and 249. No hypothesis of a particular candidate state. -/
theorem minimum_exponents (S : Finset ℕ) (k : ℕ) (hcard : S.card = k) :
    (∑ i ∈ Finset.range k, i) ≤ (∑ i ∈ S, i) ∧
      ((∑ i ∈ Finset.range k, i) = (∑ i ∈ S, i) ↔ S = Finset.range k) := by
  classical
  let T := S ∩ Finset.range k
  let A := S \ T
  let B := Finset.range k \ T
  have hTS : T ⊆ S := Finset.inter_subset_left
  have hTR : T ⊆ Finset.range k := Finset.inter_subset_right
  have hcA : A.card+T.card=k := by
    exact (Finset.card_sdiff_add_card_eq_card hTS).trans hcard
  have hcB : B.card+T.card=k := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card hTR
  have hc : A.card=B.card := by omega
  have hSA : (∑ i ∈ A, i)+(∑ i ∈ T, i)=(∑ i ∈ S,i) :=
    Finset.sum_sdiff hTS (f := fun i => i)
  have hRB : (∑ i ∈ B, i)+(∑ i ∈ T, i)=(∑ i ∈ Finset.range k,i) :=
    Finset.sum_sdiff hTR (f := fun i => i)
  have hA (i : ℕ) (hi : i ∈ A) : k ≤ i := by
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
    apply Nat.le_of_not_gt
    intro hlt
    exact hiT (Finset.mem_inter.mpr ⟨hiS,Finset.mem_range.mpr hlt⟩)
  have hB (i : ℕ) (hi : i ∈ B) : i < k :=
    Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have hsumA : (∑ _i ∈ A, k) ≤ (∑ i ∈ A,i) := Finset.sum_le_sum hA
  have hsumB : (∑ i ∈ B,i) ≤ (∑ _i ∈ B,k) :=
    Finset.sum_le_sum (fun i hi => (hB i hi).le)
  have hconst : (∑ _i ∈ A,k)=(∑ _i ∈ B,k) := by simp [hc]
  constructor
  · omega
  · constructor
    · intro heq
      have hbempty : B=∅ := by
        by_contra hn
        have hne := Finset.nonempty_iff_ne_empty.mpr hn
        have hlt : (∑ i ∈ B,i)<(∑ _i ∈ B,k) :=
          Finset.sum_lt_sum_of_nonempty hne hB
        omega
      have hrsub : Finset.range k ⊆ S := by
        intro i hi
        by_contra hn
        have hib : i ∈ B := by simp [B,T,hi,hn]
        simpa [hbempty] using hib
      exact (Finset.eq_of_subset_of_card_le hrsub (by simp [hcard])).symm
    · intro h
      rw [h]

/-- The actual exponent-label prefix of a Vandermonde permutation. -/
def exponentPrefix {N : ℕ} (π : Equiv.Perm (Fin N))
    (k : ℕ) (hk : k ≤ N) : Finset ℕ :=
  Finset.univ.map
    ⟨fun i : Fin k => (π (Fin.castLE hk i)).val, by
      intro i j e
      apply Fin.ext
      exact congrArg (fun z : Fin N => z.val) (π.injective (Fin.ext e))⟩

theorem exponentPrefix_card {N : ℕ} (π : Equiv.Perm (Fin N))
    (k : ℕ) (hk : k ≤ N) :
    (exponentPrefix π k hk).card=k := by
  simp [exponentPrefix]

theorem exponentPrefix_sum {N : ℕ} (π : Equiv.Perm (Fin N))
    (k : ℕ) (hk : k ≤ N) :
    (∑ i : Fin k, (π (Fin.castLE hk i)).val) =
      ∑ a ∈ exponentPrefix π k hk,a := by
  simp [exponentPrefix,Finset.sum_map]

/-- Every copy has the lower bound, equality fixes its exponent set. -/
theorem perm_prefix_minimum {N : ℕ} (π : Equiv.Perm (Fin N))
    (k : ℕ) (hk : k ≤ N) :
    (∑ a ∈ Finset.range k,a) ≤ (∑ i : Fin k,(π (Fin.castLE hk i)).val) ∧
      ((∑ a ∈ Finset.range k,a) = (∑ i : Fin k,(π (Fin.castLE hk i)).val) ↔
        exponentPrefix π k hk = Finset.range k) := by
  rw [exponentPrefix_sum]
  exact minimum_exponents _ _ (exponentPrefix_card π k hk)

/-- Saturating the total contribution of q Vandermonde copies forces
every individual copy to saturate, for arbitrary q and k. -/
theorem all_minimal_of_total {q k : ℕ} (F : Fin q → Finset ℕ)
    (hcard : ∀ i, (F i).card=k)
    (htotal : (∑ i : Fin q, ∑ a ∈ F i,a) =
      ∑ _i : Fin q, ∑ a ∈ Finset.range k,a) :
    ∀ i, F i=Finset.range k := by
  intro i
  by_contra hne
  have hle (j : Fin q) : (∑ a ∈ Finset.range k,a) ≤ (∑ a ∈ F j,a) :=
    (minimum_exponents _ _ (hcard j)).1
  have hi : (∑ a ∈ Finset.range k,a) < (∑ a ∈ F i,a) :=
    lt_of_le_of_ne (hle i) (fun h => hne ((minimum_exponents _ _ (hcard i)).2.mp h))
  have hlt : (∑ _i : Fin q, ∑ a ∈ Finset.range k,a) <
      (∑ i : Fin q, ∑ a ∈ F i,a) :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ i,hi⟩
  exact (ne_of_lt hlt) htotal.symm

theorem all_perm_prefix_saturated {N q k : ℕ} (hk : k ≤ N)
    (π : Fin q → Equiv.Perm (Fin N))
    (htotal : (∑ f : Fin q, ∑ i : Fin k, (π f (Fin.castLE hk i)).val) =
      ∑ _f : Fin q, ∑ a ∈ Finset.range k,a) :
    ∀ f, exponentPrefix (π f) k hk = Finset.range k := by
  apply all_minimal_of_total
  · intro f
    exact exponentPrefix_card (π f) k hk
  · simpa only [← exponentPrefix_sum] using htotal

/-- Consecutive saturated even prefixes force the next two labels
to be precisely 2j and 2j+1 in each Vandermonde copy, line133. -/
theorem saturated_pair_labels (j : ℕ) (S T : Finset ℕ)
    (hS : S=Finset.range (2*j))
    (hU : S∪T=Finset.range (2*j+2)) (hd : Disjoint S T) :
    T={2*j,2*j+1} := by
  ext i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hi
    have hlt : i < 2*j+2 := by
      apply Finset.mem_range.mp
      rw [← hU]
      exact Finset.mem_union.mpr (Or.inr hi)
    have hge : 2*j ≤ i := by
      by_contra hn
      have his : i ∈ S := by rw [hS]; exact Finset.mem_range.mpr (by omega)
      exact (Finset.disjoint_left.mp hd) his hi
    omega
  · intro hi
    have hmem : i ∈ S∪T := by
      rw [hU]
      exact Finset.mem_range.mpr (by omega)
    rcases Finset.mem_union.mp hmem with h | h
    · rw [hS] at h
      have hlt := Finset.mem_range.mp h
      omega
    · exact h

end FQHEResearch.JainPrefixSaturation
