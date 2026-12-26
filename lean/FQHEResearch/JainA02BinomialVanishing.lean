import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02BinomialVanishing
variable {K : Type*} [Field K] [CharZero K]

/-- Literal binomial-polynomial in the number u of shifted
center variables. Its degree is at most r because only
supports with at most r variables contribute. -/
noncomputable def binomialPoly (r : ℕ) (c : Fin (r+1)→K) : K[X] :=
  ∑ j : Fin (r+1),C (c j/((j.val.factorial:ℕ):K))*descPochhammer K j.val

theorem binomialPoly_degree (r : ℕ) (c : Fin (r+1)→K) :
    (binomialPoly r c).natDegree≤r := by
  unfold binomialPoly
  apply natDegree_sum_le_of_forall_le
  intro j _
  calc
    _ ≤ (descPochhammer K j.val).natDegree := natDegree_C_mul_le _ _
    _ = j.val := descPochhammer_natDegree _ _
    _ ≤ r := by have h:=j.isLt; omega

theorem binomialPoly_eval (r u : ℕ) (c : Fin (r+1)→K) :
    (binomialPoly r c).eval (u:K)=
      ∑ j : Fin (r+1),(u.choose j.val:K)*c j := by
  classical
  unfold binomialPoly
  simp only [eval_finset_sum,eval_mul,eval_C]
  apply Finset.sum_congr rfl
  intro j _
  rw [descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have h : ((j.val.factorial:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h] <;> ring

/-- Exactly the 2B more-dominant two-group splits in the
paper: u=0,…,B−1 and u=A+1,…,A+B. -/
def forbiddenSplits (A B : ℕ) : Finset ℕ :=
  Finset.range B ∪ (Finset.range B).image (fun u=>A+1+u)

theorem forbidden_disjoint (A B : ℕ) (hAB : B≤A) :
    Disjoint (Finset.range B) ((Finset.range B).image (fun u=>A+1+u)) := by
  classical
  rw [Finset.disjoint_left]
  intro u hu hv
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hv
  have hu' := Finset.mem_range.mp hu
  omega

theorem forbidden_card (A B : ℕ) (hAB : B≤A) :
    (forbiddenSplits A B).card=2*B := by
  classical
  unfold forbiddenSplits
  rw [Finset.card_union_of_disjoint (forbidden_disjoint A B hAB),Finset.card_image_of_injective _ (by intro a b h; change A+1+a=A+1+b at h; omega)]
  simp
  omega

/-- Crucial rigorous Eq15 root count: if the coefficient of a
degree-r group shift vanishes on every strictly larger
partition, then at r<2B it vanishes on EVERY split, including
the original u=B or A, not merely a sample. -/
theorem low_order_shift_zero (A B r : ℕ) (hAB : B≤A) (hr : r<2*B)
    (c : Fin (r+1)→K)
    (h : ∀ u∈forbiddenSplits A B, ∑ j : Fin (r+1),(u.choose j.val:K)*c j=0) :
    ∀ u : ℕ,∑ j : Fin (r+1),(u.choose j.val:K)*c j=0 := by
  classical
  let P := binomialPoly r c
  let S : Finset K := (forbiddenSplits A B).image (fun u : ℕ=>(u:K))
  have hS : S.card=2*B := by
    unfold S
    rw [Finset.card_image_of_injective _ Nat.cast_injective,forbidden_card A B hAB]
  have hz (x : K) (hx : x∈S) : P.eval x=0 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    rw [binomialPoly_eval]
    exact h u hu
  have hdeg : P.natDegree<S.card := by
    rw [hS]
    exact lt_of_le_of_lt (binomialPoly_degree r c) hr
  have hp : P=0 := by
    by_contra hn
    have hsub : S⊆P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hn]
      exact hz x hx
    have hc := Finset.card_le_card hsub
    have hd := Multiset.toFinset_card_le (m:=P.roots)
    have hdg : (P.roots.card : WithBot ℕ) ≤ (P.natDegree : WithBot ℕ) := le_trans (Polynomial.card_roots hn) (Polynomial.degree_le_natDegree)
    have he : P.roots.card ≤ P.natDegree := WithBot.coe_le_coe.mp hdg
    exact (not_lt_of_ge (le_trans hc (le_trans hd he))) hdeg
  intro u
  rw [← binomialPoly_eval,show binomialPoly r c=0 from hp]
  simp

end FQHEResearch.JainA02BinomialVanishing
