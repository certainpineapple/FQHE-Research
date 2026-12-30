import FQHEResearch.StaticD03Dimer
import FQHEResearch.StaticD03NoKernel
import FQHEResearch.StaticD01Weights
import Mathlib.Data.Nat.Choose.Sum

/-! The two inactive inputs of (D.7) vanish before elimination.
At the active pair the single surviving jet has exactly unit contact
on dividing by the Bargmann norm. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial JainDifferencePrime
noncomputable section

def pure {n : ℕ} (f : P n) (s : Pattern n) := if s = (fun _ => false) then f else 0

theorem pure_zero {n l : ℕ} {f : P (n+1)}
    (h : ∀ i j, i ≠ j → difference i j ^ (l+1) ∣ f) : Zero l (pure f) := by
  intro i j hij s
  have h' (t : Pattern (n+1)) : difference i j ^ (l+1) ∣ pure f t := by
    unfold pure
    split_ifs
    · exact h i j hij
    · exact dvd_zero _
  split_ifs
  · exact (vanish_iff i j hij _ _).mpr (h' s)
  · rw [vanish_iff i j hij, vanish_iff i j hij]
    exact ⟨dvd_add (h' s) (h' _), dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
      (dvd_sub (h' _) (h' _))⟩

def vandermonde : P 3 := ∏ i, factor i

theorem vandermonde_ne (l : ℕ) : vandermonde ^ l ≠ 0 := by
  letI : NoZeroDivisors (P 3) := finiteMvPolynomial_noZeroDivisors ℂ 3
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (difference_prime _ _ (edge_ne i)).ne_zero)

theorem inactive_triple (l : ℕ) : Zero l (pure (vandermonde^(l+2))) := by
  apply pure_zero
  intro i j hij
  apply dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
  apply pow_dvd_pow_of_dvd
  have he : ∃ k, edge k = (i,j) ∨ edge k = (j,i) :=
    (show ∀ i j : Fin 3, i ≠ j → ∃ k, edge k = (i,j) ∨ edge k = (j,i) by decide) i j hij
  obtain ⟨k,hk⟩ := he
  apply dvd_trans _ (Finset.dvd_prod_of_mem factor (Finset.mem_univ k))
  rcases hk with h | h
  · simp [factor, h]
  · refine ⟨-1, ?_⟩
    simp [factor, h, difference]

theorem inactive_pair (l : ℕ) : Zero l (pure (delta^(l+2))) := by
  apply pure_zero
  intro i j hij
  apply dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
  apply pow_dvd_pow_of_dvd
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact dvd_refl _
  · refine ⟨-1, ?_⟩
    change X (1:Fin 2) - X 0 = (X 0 - X 1) * (-1 : P 2)
    ring
  · exact (hij rfl).elim

theorem active_pair_jet (l : ℕ) :
    displace 0 1 (delta^l) = Polynomial.C (2^l : P 2) * Polynomial.X^l := by
  rw [delta, map_pow, displaced_difference _ _ (by decide), mul_pow, map_pow, map_ofNat]

/-- Squared binomial coefficients times the two orbital factorials. -/
def pairMass (l : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (l+1), l.choose k ^ 2 * Nat.factorial k * Nat.factorial (l-k)

theorem pairMass_eq (l : ℕ) : pairMass l = 2^l * Nat.factorial l := by
  unfold pairMass
  rw [← Nat.sum_range_choose, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sq, mul_assoc, mul_assoc, ← mul_assoc (l.choose k) (Nat.factorial k),
    Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem pair_unit (l : ℕ) :
    StaticD01.planeWeight (l+1) * (2^l : ℝ)^2 * (1/2) / pairMass l = 1 := by
  have hf := Nat.factorial_pos l
  rw [pairMass_eq, StaticD01.planeWeight, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end
end FQHEResearch.StaticD03.Plane