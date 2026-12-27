import FQHEResearch.JainA08SqueezeDefs
import Mathlib.Order.Interval.Finset.Fin

/-! The lower-tail sums of a sorted list are recovered by truncating its entries.
This also handles squeezes that change the order of several orbitals. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Squeeze

variable {n : ℕ} {fermion : Prop} {r a : Fin n → ℕ}

theorem prefixSum_eq_Iio (a : Fin n → ℕ) (b : Fin n) :
    prefixSum a b.val = ∑ i ∈ Finset.Iio b, a i := by
  unfold prefixSum
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i : Fin n => i.val < b.val) = Finset.Iio b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
  rw [h]

private theorem cap_bound (a : Fin n → ℕ) (S : Finset (Fin n)) (c : ℕ) :
    (∑ i, min (a i) c) ≤ (∑ i ∈ S, a i) + (n - S.card) * c := by
  rw [← Finset.sum_add_sum_compl S]
  apply Nat.add_le_add (Finset.sum_le_sum fun _ _ => min_le_left _ _)
  calc
    _ ≤ ∑ _i ∈ Sᶜ, c := Finset.sum_le_sum fun _ _ => min_le_right _ _
    _ = _ := by simp [Finset.card_compl]

private theorem cap_exact (ha : Monotone a) (b : Fin n) :
    (∑ i, min (a i) (a b)) = prefixSum a b.val + (n - b.val) * a b := by
  rw [← Finset.sum_add_sum_compl (Finset.Iio b), prefixSum_eq_Iio]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    exact min_eq_left (ha (Finset.mem_Iio.mp hi).le)
  · calc
      _ = ∑ _i ∈ (Finset.Iio b)ᶜ, a b := by
        apply Finset.sum_congr rfl
        intro i hi
        exact min_eq_right (ha (le_of_not_gt fun h =>
          Finset.mem_compl.mp hi (Finset.mem_Iio.mpr h)))
      _ = _ := by simp [Finset.card_compl]

/-- Any choice of k particles costs at least the first k occupied orbitals. -/
theorem prefixSum_le_sum (ha : Monotone a) (S : Finset (Fin n)) :
    prefixSum a S.card ≤ ∑ i ∈ S, a i := by
  have hcard : S.card ≤ n := by simpa using S.card_le_univ
  rcases hcard.eq_or_lt with h | h
  · have hu := S.eq_univ_of_card (by simpa using h)
    rw [h, prefix_total, hu]
  · let b : Fin n := ⟨S.card, h⟩
    have H := cap_bound a S (a b)
    rw [cap_exact ha b] at H
    exact Nat.le_of_add_le_add_right H

/-- The two changed summands can be isolated before taking any order statistic. -/
private theorem balance (g : ℕ → ℕ) {i j : Fin n} {t : ℕ} (σ : Equiv.Perm (Fin n))
    (hij : i < j) (hs : ∀ l, a (σ l) = transfer r i j t l) :
    (∑ l, g (a l)) + g (r i) + g (r j) =
      (∑ l, g (r l)) + g (r i + t) + g (r j - t) := by
  have h (l : Fin n) :
      g (a (σ l)) + (if l = i then g (r i) else 0) + (if l = j then g (r j) else 0) =
        g (r l) + (if l = i then g (r i + t) else 0) + (if l = j then g (r j - t) else 0) := by
    rw [hs, transfer]
    by_cases hi : l = i
    · subst l
      simp [hij.ne, add_comm]
    by_cases hj : l = j
    · subst l
      simp [hij.ne', add_comm]
    simp [hi, hj]
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl fun l _ => h l
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at H
  rw [Equiv.sum_comp σ (fun l => g (a l))] at H
  exact H

theorem Squeeze.dominates (h : Squeeze fermion r a) : Dominates r a := by
  obtain ⟨hr, _, i, j, t, σ, hij, ht, hgap, hs⟩ := h
  have htot : prefixSum a n = prefixSum r n := by
    rw [prefix_total, prefix_total]
    have H := balance id σ hij hs
    simp only [id_eq] at H
    omega
  refine ⟨htot, fun k hk => ?_⟩
  rcases hk.eq_or_lt with h | h
  · rw [h, htot]
  let b : Fin n := ⟨k, h⟩
  let c := r b
  have H := balance (fun x => min x c) σ hij hs
  dsimp only at H
  have hcap : (∑ l, min (r l) c) ≤ ∑ l, min (a l) c := by omega
  have hb := hcap.trans (cap_bound a (Finset.Iio b) c)
  change (∑ l, min (r l) (r b)) ≤ _ at hb
  rw [cap_exact hr.1 b, ← prefixSum_eq_Iio, Fin.card_Iio] at hb
  exact Nat.le_of_add_le_add_right hb

theorem Reachable.dominates (h : Reachable fermion r a) : Dominates r a := by
  induction h with
  | refl => exact Dominates.refl _
  | tail _ step ih => exact ih.trans step.dominates

end FQHEResearch.JainA08Squeeze
