import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace FQHEResearch.JainPrimePowersProduct

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Cancelling a coprime-to-prime factor from a prime-power
divisibility statement. No UFD global assumption is necessary. -/
theorem prime_power_cancel (p A B : R) (k : ℕ) (hp : Prime p)
    (hn : ¬ p∣A) (h : p^k∣A*B) : p^k∣B := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    have hpd : p∣p^(k+1) := ⟨p^k,by rw [pow_succ']⟩
    have hmul := dvd_trans hpd h
    have hb : p∣B := (hp.dvd_or_dvd hmul).resolve_left hn
    obtain ⟨B',hB⟩ := hb
    obtain ⟨C,hC⟩ := h
    have he : p*(A*B')=p*(p^k*C) := by
      calc
        _ = A*(p*B') := by ring
        _ = A*B := by rw [← hB]
        _ = p^(k+1)*C := hC
        _ = _ := by rw [pow_succ']; ring
    have hc := mul_left_cancel₀ hp.ne_zero he
    obtain ⟨D,hD⟩ := ih B' ⟨C,hc⟩
    refine ⟨D,?_⟩
    rw [hB,hD,pow_succ']
    ring

theorem prime_not_dvd_power (p A : R) (k : ℕ) (hp : Prime p) (hn : ¬ p∣A) :
    ¬ p∣A^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact fun h => hp.not_unit (isUnit_of_dvd_one h)
  | succ k ih =>
    rw [pow_succ]
    exact fun h => (hp.dvd_or_dvd h).elim ih hn

/-- Pairwise distinct prime factors each dividing an actual
polynomial to exponent k imply that their complete product of
powers divides it, not merely pairwise pointwise divisibility. -/
theorem independent_prime_powers_product {I : Type*} [DecidableEq I]
    (S : Finset I) (f : I → R) (k : ℕ) (P : R)
    (hp : ∀ i∈S,Prime (f i))
    (hn : ∀ i∈S,∀ j∈S,i≠j→¬ f i∣f j)
    (hd : ∀ i∈S,f i^k∣P) :
    (∏ i∈S,f i^k)∣P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨Q,hQ⟩ := hd a (Finset.mem_insert_self _ _)
    have hS (i : I) (hi : i∈S) : f i^k∣Q := by
      apply prime_power_cancel (f i) (f a^k) Q k (hp i (Finset.mem_insert_of_mem hi))
      · exact prime_not_dvd_power (f i) (f a) k (hp i (Finset.mem_insert_of_mem hi))
          (hn i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) (by
            intro he
            exact ha (he ▸ hi)))
      · rw [← hQ]
        exact hd i (Finset.mem_insert_of_mem hi)
    obtain ⟨T,hT⟩ := ih Q
      (fun i hi => hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hn i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      hS
    refine ⟨T,?_⟩
    rw [Finset.prod_insert ha,hQ,hT]
    ring

end FQHEResearch.JainPrimePowersProduct
