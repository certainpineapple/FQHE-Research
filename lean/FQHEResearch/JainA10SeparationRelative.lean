import FQHEResearch.JainA02PhysicalRelative

/-! The order-m symbol of the diagonal ideal. The part of the
quadratic vector field left after removing its constant and linear
terms raises the order by one. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q m : ℕ} {o : Fin (q+1)} {f : P q}

theorem diff_mul_order (hf : f ∈ relativeIdeal o Finset.univ m) (j : Fin (q+1)) :
    diff o j * f ∈ relativeIdeal o Finset.univ (m+1) := by
  unfold relativeIdeal at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    exact Ideal.subset_span ⟨Fin.cons ⟨j,Finset.mem_univ _⟩ w, by
      simp [relativeGenerator,Fin.prod_univ_succ]⟩
  | zero => rw [mul_zero]; exact Ideal.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Ideal.add_mem _ ha hb
  | smul r a _ ha =>
    change diff o j * (r*a) ∈ _
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ ha

private theorem derivative_generator (o i : Fin (q+1))
    (w : Fin m → {j : Fin (q+1) // j ∈ (Finset.univ : Finset (Fin (q+1)))}) :
    diff o i ^ 2 * chargedPartial i (relativeGenerator o Finset.univ w) ∈
      relativeIdeal o Finset.univ (m+1) := by
  induction m with
  | zero =>
    have hz : chargedPartial i (1 : P q) = 0 := by simpa using chargedPartial_C i 1
    simp [relativeGenerator, hz]
  | succ m ih =>
    let t := fun j : Fin m => w j.succ
    have he : relativeGenerator o Finset.univ w =
        diff o (w 0).val * relativeGenerator o Finset.univ t := Fin.prod_univ_succ _
    have ht : relativeGenerator o Finset.univ t ∈ relativeIdeal o Finset.univ m :=
      Ideal.subset_span ⟨t,rfl⟩
    rw [he, chargedPartial_mul, mul_add]
    apply Ideal.add_mem
    · rw [mul_left_comm _ (chargedPartial i _), pow_two, mul_assoc]
      exact Ideal.mul_mem_left _ _ (diff_mul_order (diff_mul_order ht i) i)
    · rw [mul_left_comm]
      exact diff_mul_order (ih t) _

theorem derivative_order (hf : f ∈ relativeIdeal o Finset.univ m) (i : Fin (q+1)) :
    diff o i ^ 2 * chargedPartial i f ∈ relativeIdeal o Finset.univ (m+1) := by
  unfold relativeIdeal at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    exact derivative_generator _ _ w
  | zero =>
    have hz : chargedPartial i (0 : P q) = 0 := by simpa using chargedPartial_C i 0
    rw [hz, mul_zero]
    exact Ideal.zero_mem _
  | add a b _ _ ha hb => rw [chargedPartial_add, mul_add]; exact Ideal.add_mem _ ha hb
  | smul r a ha h =>
    change diff o i ^ 2 * chargedPartial i (r*a) ∈ _
    rw [chargedPartial_mul, mul_add, mul_left_comm _ r]
    apply Ideal.add_mem _ _ (Ideal.mul_mem_left _ _ h)
    rw [mul_left_comm _ (chargedPartial i _), pow_two, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (diff_mul_order ha i))

theorem quadratic_remainder (hf : f ∈ relativeIdeal o Finset.univ m) :
    vectorField Finset.univ 2 f - 2*X o*vectorField Finset.univ 1 f +
      X o^2*vectorField Finset.univ 0 f ∈ relativeIdeal o Finset.univ (m+1) := by
  unfold vectorField
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Submodule.sum_mem
  intro i _
  convert derivative_order hf i using 1
  unfold diff
  ring

end FQHEResearch.JainA10Separation
