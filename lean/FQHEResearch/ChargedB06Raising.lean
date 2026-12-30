import FQHEResearch.ChargedB06Derivative

/-! Boundary rows of the common derivative. The relaxed prefix bounds
are exhaustive since each contributing term adds exactly one power. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal

variable {n f D : ℕ}

theorem weak_of_increment {a : Fin n →₀ ℕ} {i : Fin n}
    (ha : Allowed f D 0 1 0 D (⇑(Finsupp.single i 1 + a : Fin n →₀ ℕ))) :
    Allowed f (D-1) 1 1 0 (D-1) a := by
  have hs (s : Finset (Fin n)) :
      ∑ j ∈ s, (Finsupp.single i 1 + a : Fin n →₀ ℕ) j =
        (if i ∈ s then 1 else 0) + ∑ j ∈ s, a j := by
    simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have he := (ha.bound j).2
    rw [Finsupp.add_apply] at he
    omega
  · have he := ha.degree
    rw [hs, if_pos (Finset.mem_univ _)] at he
    omega
  · intro s hn
    have he := ha.order s hn
    rw [hs] at he
    split at he <;> omega

theorem raising_iff {c : ℕ → ℂ} {v : P n} (hn : n+1 < 16)
    (hc : ∀ a : Fin (n+1) →₀ ℕ, coeff a v = c (word a))
    (hz : ∀ k ∉ labels (n+1) f D 0, c k = 0) :
    c ∈ highest (n+1) f D ↔ (∑ i, chargedPartial i v) = 0 := by
  constructor
  · intro hh
    ext a
    rw [coeff_zero]
    by_cases ha : word a ∈ labels (n+1) f (D-1) 1
    · rw [grouped_derivative hn hc hz, hh.2 _ ha]
    rw [derivative_sum hc]
    apply Finset.sum_eq_zero
    intro i _
    rw [← word_increment, hz, mul_zero]
    intro hm
    exact ha ((word_mem_labels hn).mpr (weak_of_increment ((word_mem_labels hn).mp hm)))
  · intro hv
    refine ⟨hz, ?_⟩
    intro b hb
    obtain ⟨a,_,rfl⟩ := mem_labels.mp hb
    let e := Finsupp.equivFunOnFinite.symm a
    have he := grouped_derivative hn hc hz e
    rw [hv, coeff_zero] at he
    exact he.symm

end FQHEResearch.ChargedB06
