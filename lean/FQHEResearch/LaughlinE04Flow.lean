import FQHEResearch.LaughlinE04Series

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open PowerSeries

variable {R : Type} [CommRing R] {p q : PowerSeries R} {a b : ℕ → R}

/-- A unit-constant series with prescribed logarithmic derivative. -/
def Flow (p : PowerSeries R) (a : ℕ → R) : Prop :=
  constantCoeff R p = 1 ∧ derivative R p = mk a * p

lemma Flow.mul (hp : Flow p a) (hq : Flow q b) :
    Flow (p*q) (fun k => a k + b k) := by
  have hs : mk (fun k => a k + b k) = mk a + mk b := by
    ext k
    rw [map_add, coeff_mk, coeff_mk, coeff_mk]
  refine ⟨by rw [map_mul, hp.1, hq.1, mul_one], ?_⟩
  rw [Derivation.leibniz, hp.2, hq.2, hs, smul_eq_mul, smul_eq_mul]
  ring

lemma flow_one : Flow (1 : PowerSeries R) (fun _ => 0) := by
  have hz : mk (fun _ => (0 : R)) = 0 := by ext k; rw [coeff_mk, map_zero]
  simp [Flow, hz]

lemma flow_prod {ι : Type} (s : Finset ι) (f : ι → PowerSeries R) (g : ι → ℕ → R)
    (h : ∀ i ∈ s, Flow (f i) (g i)) :
    Flow (∏ i ∈ s, f i) (fun k => ∑ i ∈ s, g i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (flow_one (R := R))
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma Flow.pow (hp : Flow p a) (r : ℕ) : Flow (p^r) (fun k => r * a k) := by
  induction r with
  | zero => simpa using (flow_one (R := R))
  | succ r ih =>
    simpa [pow_succ, add_mul] using ih.mul hp

lemma back_deriv (x : R) :
    mk (fun k : ℕ => x ^ (k + 1)) = C R x * back x := by
  ext k
  rw [coeff_mk, coeff_C_mul, coeff_back, pow_succ']

lemma flow_forward (x : R) : Flow (forward x) (fun k => -x ^ (k+1)) := by
  have hn : mk (fun k : ℕ => -x ^ (k+1)) = - (C R x * back x) := by
    rw [← back_deriv]
    ext k
    rw [map_neg, coeff_mk, coeff_mk]
  refine ⟨by simp [forward], ?_⟩
  rw [hn, neg_mul, mul_assoc, mul_comm (back x), forward_back, mul_one]
  simp [forward, Derivation.leibniz]

lemma flow_back (x : R) : Flow (back x) (fun k => x ^ (k+1)) := by
  refine ⟨by simp [back], ?_⟩
  have h := congrArg (derivative R) (forward_back x)
  have hf : derivative R (forward x) = - C R x := by
    simp [forward, Derivation.leibniz]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hf, show derivative R 1 = 0 by simp] at h
  rw [back_deriv]
  calc
    _ = back x * (forward x * derivative R (back x)) := by
      rw [← mul_assoc, mul_comm (back x), forward_back, one_mul]
    _ = _ := by
      have h' : forward x * derivative R (back x) = back x * C R x := by
        rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
        exact h
      rw [h']
      ring

lemma Flow.recursion (hp : Flow p a) (n : ℕ) :
    coeff R (n+1) p * (n+1) = ∑ k : Fin (n+1), a k.val * coeff R (n-k.val) p := by
  rw [← coeff_derivative, hp.2, coeff_mul]
  simp only [coeff_mk]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * coeff R j p),
    Fin.sum_univ_eq_sum_range (fun i => a i * coeff R (n-i) p)]

end FQHEResearch.LaughlinE04
