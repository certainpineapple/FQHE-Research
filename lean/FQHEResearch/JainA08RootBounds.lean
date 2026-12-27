import FQHEResearch.JainA08Root
import FQHEResearch.JainActualSubsetDegree

/-! Paper I, §21. Comparison with the actual determinant subset bound. -/

namespace FQHEResearch.JainA08Root
open FQHEResearch.JainA08Squeeze
open FQHEResearch.JainActualSubsetDegree

variable {n p k : ℕ}

/-- Eq. (sq:end) in the convention that every determinant exponent
has been shifted up by one. -/
theorem prefix_root_correction (hn : 2 ≤ n) (hp : 1 ≤ p) (hk : k ≤ 2*n) :
    prefixSum (root n p) k + k =
      subsetMinimum p k + (if k = 1 ∨ k + 1 = 2*n then 1 else 0) :=
  prefix_root_exact hn hp hk

theorem prefix_root_middle_shifted (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hk : 2 ≤ k) (hkn : k + 2 ≤ 2*n) :
    prefixSum (root n p) k + k = subsetMinimum p k := by
  rw [prefix_root_correction hn hp (by omega), if_neg (by omega), Nat.add_zero]

theorem prefix_root_middle (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hk : 2 ≤ k) (hkn : k + 2 ≤ 2*n) :
    prefixSum (root n p) k = subsetMinimum p k - k := by
  rw [← prefix_root_middle_shifted hn hp hk hkn, Nat.add_sub_cancel]

/-- A configuration squeezed from the root stays inside the flux window. -/
theorem dominates_root_flux (hn : 2 ≤ n) (hp : 1 ≤ p) {a : Fin (2*n) → ℕ}
    (ha : Monotone a) (h : Dominates (root n p) a) (i : Fin (2*n)) :
    a i ≤ flux n p := by
  have ht := h.1
  rw [prefix_total, prefix_root_total hn hp] at ht
  have he := prefix_penultimate a (by omega)
  have hr := prefix_root_penultimate hn hp
  have hd := h.2 (2*n-1) (by omega)
  have hi : i ≤ (⟨2*n-1, by omega⟩ : Fin (2*n)) := by
    change i.val ≤ 2*n-1
    omega
  exact (ha hi).trans (by omega)

/-- The middle prefixes come from Eq. (11). The final particle is
controlled by the flux bound and the exact total degree. -/
theorem dominates_root (hn : 2 ≤ n) (hp : 1 ≤ p) {a : Fin (2*n) → ℕ}
    (htotal : (∑ i, a i) = n * flux n p)
    (hflux : ∀ i, a i ≤ flux n p)
    (hmiddle : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ 2*n → subsetMinimum p k - k ≤ prefixSum a k) :
    Dominates (root n p) a := by
  have ht : prefixSum a (2*n) = prefixSum (root n p) (2*n) := by
    rw [prefix_total, htotal, prefix_root_total hn hp]
  refine ⟨ht, fun j hj => ?_⟩
  by_cases h₀ : j = 0
  · simp [h₀, prefixSum]
  by_cases h₁ : j = 1
  · rw [h₁, prefix_root_one hn hp]
    exact Nat.zero_le _
  by_cases ht' : j = 2*n
  · rw [ht', ht]
  by_cases hlast : j = 2*n-1
  · rw [hlast]
    have he := prefix_penultimate a (by omega)
    have hf := hflux ⟨2*n-1, by omega⟩
    have hr := prefix_root_penultimate hn hp
    omega
  rw [prefix_root_middle hn hp (by omega) (by omega)]
  exact hmiddle j (by omega) (by omega)

end FQHEResearch.JainA08Root
