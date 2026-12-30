import FQHEResearch.ChargedB03Dressed

/-! Integral representatives in the normalization of B.12.
The promotion acts on one of the n+1 second-level orbitals,
and no term promotes an e orbital. -/

namespace FQHEResearch.SingleHole
open JainA05LocalRows Exciton Polynomial PowerQP
open SingleQP hiding Row

variable {n m q l u : ℕ}

theorem projection_two (p : ℕ) (d : Fin (q+1) ≃ Fin l ⊕ Fin u)
    (hl : l ≤ m+1) (hu : u ≤ m+3) :
    let R := block d (slope (p*q) m)
    ∃ F G H, Represents (p*q) m (lift ∘ R) F G H ∧
      normFactor p m q • actualProjection p m F G H (occupied q) = localDet p R := by
  intro R
  obtain ⟨F,G,H,h⟩ := spinors (lift ∘ R) (fun i => low_physical (block_low d (p*q) hl hu i))
  exact ⟨F,G,H,h,(integral_alt _ _ _ _ h).trans (alt_lift p R)⟩

theorem promote_upper (D m j : ℕ) (s : ℂ) :
    promote D m (upper s j) = third D m (X^(j+3)) := by
  simp [promote,upper,pow_add,mul_comm]

theorem dressed_sum (hn : 4 ≤ n) (p : ℕ) :
    dressedHole hn p =
      ∑ j : Fin (n-1+2), replaceRow (lift ∘ input hn p)
        ((innerList hn).symm (.inr j)).succ (chargedVandermonde ^ p)
        (third (p*(2*n)) (n-1) (X^(j.val+3))) := by
  rw [dressedHole,coherent,Fin.sum_univ_succ,← (innerList hn).symm.sum_comp,
    Fintype.sum_sum_type]
  simp only [input,head_zero,head_succ,block,Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr,
    promote_e,promote_upper,map_zero,Finset.sum_const_zero,zero_add]

theorem dressed_physical (hn : 4 ≤ n) (p : ℕ) (i j : Fin (2*n+1)) :
    Physical (p*(2*n)) (n-1) (promoted p (n-1) (input hn p) i j) := by
  by_cases h : j = i
  · subst j
    rw [promoted,Function.update_self]
    have hz : Physical (p*(2*n)) (n-1) 0 :=
      low_physical (Submodule.zero_mem (Shell p (n-1) (2*n)))
    cases i using Fin.cases with
    | zero => rw [input,head_zero,promote_e]; exact hz
    | succ i =>
      rw [input,head_succ,block]
      cases (innerList hn) i with
      | inl j => rw [Sum.elim_inl,promote_e]; exact hz
      | inr j =>
        rw [Sum.elim_inr,promote_upper]
        exact third_physical _ _ (by rw [natDegree_X_pow]; omega)
  rw [promoted,Function.update_of_ne h,Function.comp_apply]
  apply low_physical
  rw [input]
  cases j using Fin.cases with
  | zero => rw [head_zero]; exact e_low _ le_rfl
  | succ j =>
    rw [head_succ,block]
    cases (innerList hn) j with
    | inl k => exact e_low _ (by omega : k.val ≤ n-1)
    | inr k => exact upper_low _ (by omega : k.val ≤ n-1+2)

theorem projection_three (hn : 4 ≤ n) (p : ℕ) :
    ∃ F G H : Fin (2*n+1) → Fin (2*n+1) → ℂ[X],
    (∀ i, Represents (p*(2*n)) (n-1) (promoted p (n-1) (input hn p) i) (F i) (G i) (H i)) ∧
    normFactor p (n-1) (2*n) •
      (∑ i, actualProjection p (n-1) (F i) (G i) (H i) (occupied (2*n))) = dressedHole hn p := by
  choose F G H h using fun i => spinors _ (dressed_physical hn p i)
  refine ⟨F,G,H,h,?_⟩
  rw [Finset.smul_sum,dressedHole,coherent]
  exact Finset.sum_congr rfl fun i _ => integral_alt _ _ _ _ (h i)

end FQHEResearch.SingleHole
