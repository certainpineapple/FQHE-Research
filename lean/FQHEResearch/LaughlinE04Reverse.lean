import FQHEResearch.LaughlinE04Window

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial

variable {n : ℕ} {a b : Expo n} {p q : P n}

def contract (h : Expo n → ℝ) : P n →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun i => LinearMap.mul ℝ ℝ (h i))

lemma contract_monomial (h : Expo n → ℝ) (i : Expo n) (v : ℝ) :
    contract h (monomial i v) = h i * v := by
  change Finsupp.lsum ℝ (fun i => LinearMap.mul ℝ ℝ (h i)) (Finsupp.single i v) = _
  rw [Finsupp.lsum_single]
  rfl

lemma contract_apply (h : Expo n → ℝ) (p : P n) :
    contract h p = ∑ i ∈ p.support, h i * coeff i p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact sum_congr rfl fun i _ => contract_monomial h i _

lemma contract_mul (h : Expo n → ℝ) (p q : P n) :
    contract h (p*q) = contract (fun i => contract (fun j => h (j+i)) q) p := by
  rw [p.as_sum, q.as_sum, sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, map_sum, contract_monomial, map_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [monomial_mul, contract_monomial, contract_monomial, add_comm i j]
  ring

/-- Reversal in the box b, characterized as an adjoint identity. -/
def Mirror (b : Expo n) (p q : P n) : Prop :=
  ∀ (F : P n) (e : Expo n), coeff (b+e) (q*F) = contract (fun i => coeff (i+e) F) p

variable {u v : P n}

lemma Mirror.sub (hp : Mirror b p u) (hq : Mirror b q v) : Mirror b (p-q) (u-v) := by
  intro F e
  rw [sub_mul, coeff_sub, map_sub, hp, hq]

lemma Mirror.mul (hp : Mirror a p u) (hq : Mirror b q v) : Mirror (a+b) (p*q) (u*v) := by
  intro F e
  rw [mul_assoc, add_assoc, hp, contract_mul]
  congr 2
  funext i
  rw [add_left_comm i b, hq]
  simp only [add_assoc]

lemma mirror_monomial (i j : Expo n) (v : ℝ) :
    Mirror (i+j) (monomial i v) (monomial j v) := by
  intro F e
  rw [add_comm i j, add_assoc, coeff_monomial_mul, contract_monomial, mul_comm]

lemma mirror_of_support (h : ∀ i ∈ p.support, i ≤ b) : ∃ q, Mirror b p q := by
  refine ⟨∑ i ∈ p.support, monomial (b-i) (coeff i p), fun F e => ?_⟩
  rw [sum_mul, coeff_sum, contract_apply]
  refine sum_congr rfl fun i hi => ?_
  have he : b + e = (b-i) + (i+e) := by rw [← add_assoc, tsub_add_cancel_of_le (h i hi)]
  rw [he, coeff_monomial_mul, mul_comm]

lemma mirror_prod {ι : Type} (s : Finset ι) (p q : ι → P n) (b : ι → Expo n)
    (h : ∀ i ∈ s, Mirror (b i) (p i) (q i)) :
    Mirror (∑ i ∈ s, b i) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using mirror_monomial (n := n) 0 0 1
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end FQHEResearch.LaughlinE04
