import FQHEResearch.ChargedB09Masks
import FQHEResearch.ChargedB09Xor
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! Injectivity of a binary Slater label on strictly ordered tuples. -/

namespace FQHEResearch.ChargedB09.Electronic

theorem word_bit (l : List ℕ) (hl : l.Nodup) (i : ℕ) :
    (word l).testBit i = true ↔ i ∈ l := by
  induction l generalizing i with
  | nil => simp [word]
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hl
    have hd : 2^a &&& word t = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases h : j = a
      · subst j
        have hz : (word t).testBit a = false := Bool.eq_false_iff.mpr (mt (ih ht a).mp ha)
        simp [hz]
      · simp [Nat.testBit_two_pow,h,Ne.symm h]
    rw [show word (a::t) = 2^a + word t by simp [word], ← or_of_disjoint _ _ hd]
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      ih ht,List.mem_cons]
    tauto

def code {n : ℕ} (a : Fin n → ℕ) := word (List.ofFn a)

theorem code_injective {n : ℕ} {a b : Fin n → ℕ} (ha : StrictMono a)
    (hb : StrictMono b) (he : code a = code b) : a = b := by
  apply (ha.range_inj hb).mp
  ext i
  have h₁ := word_bit (List.ofFn a) (List.nodup_ofFn.mpr ha.injective) i
  have h₂ := word_bit (List.ofFn b) (List.nodup_ofFn.mpr hb.injective) i
  unfold code at he
  rw [he] at h₁
  simpa only [List.mem_ofFn,Set.mem_range] using h₁.symm.trans h₂

theorem code_sum {n : ℕ} (a : Fin n → ℕ) : code a = ∑ i, 2 ^ a i := by
  rw [code,word,List.map_ofFn,Fin.sum_ofFn]
  rfl

theorem code_step {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    code (Function.update a i (a i + 1)) = code a + (1 <<< a i) := by
  rw [code_sum,code_sum,Nat.shiftLeft_eq,one_mul]
  have h (j : Fin n) : 2 ^ Function.update a i (a i+1) j =
      2 ^ a j + if i=j then 2 ^ a j else 0 := by
    by_cases e : i = j
    · subst j; simp [pow_succ,Nat.mul_two]
    · simp [e,Ne.symm e]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

end FQHEResearch.ChargedB09.Electronic
