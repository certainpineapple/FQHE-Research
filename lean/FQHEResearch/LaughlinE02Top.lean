import FQHEResearch.LaughlinE02Read

/-! Of the terms in the changed south test only the homogeneous
component of degree a contributes to a centered coefficient. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A : ℕ} {d : ℤ}

theorem probe_grade (A i : ℕ) : (probe ℂ A i).IsHomogeneous 1 := by
  unfold probe
  split
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

theorem top_test (q : Label a A d) (x : Exp a) (n : ℕ) :
    coeff (tag q) (∏ i, ((if x i = n then 1 else 0) + probe ℂ A (x i))) = select q x := by
  let f (i : Fin a) : Y := probe ℂ A (x i)
  let g (i : Fin a) : Y := if x i = n then 1 else 0
  have hg (i) : (g i).IsHomogeneous 0 := by
    unfold g
    split
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  have hp : (∏ i, (g i + f i)) = ∏ i, (f i + g i) := by simp only [add_comm]
  change coeff (tag q) (∏ i, (g i + f i)) = _
  rw [hp, Finset.prod_add, coeff_sum, Finset.sum_eq_single Finset.univ]
  · rw [Finset.sdiff_self, Finset.prod_empty, mul_one]
    by_cases h : ∀ i, x i < A
    · have he (i) : f i = X (x i) := if_pos (h i)
      simp only [he, mark_mono, coeff_monomial]
      by_cases hm : mark x = tag q <;> simp [select, hm, h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have he : ∏ j, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      simp [he, select, h]
  · intro S hS hn
    have h₁ := IsHomogeneous.prod S f (fun _ => 1) (fun i _ => probe_grade A (x i))
    have h₂ := IsHomogeneous.prod (Finset.univ \ S) g (fun _ => 0) (fun i _ => hg i)
    have h := h₁.mul h₂
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h
    apply h.coeff_eq_zero
    rw [tag, mark_degree]
    have ht := Finset.card_lt_card (show S ⊂ Finset.univ from
      ⟨Finset.subset_univ _, fun he => hn (Finset.Subset.antisymm (Finset.subset_univ _) he)⟩)
    rw [Finset.card_univ, Fintype.card_fin] at ht
    exact ht.ne'
  · simp

def positions (e : Layout N a b) (σ : Perm (Fin N)) (k : Fin a → Fin N) : Exp a :=
  fun i => (σ (left e i)).val + (k i).val

theorem changed_factor (hA : A ≤ N-1) (p q : Label a A d)
    (e : Layout N a b) (σ τ : Perm (Fin N)) (k : Fin a → Fin N) :
    entry p q (∏ i, U N A (σ (left e i)) (k i) * T N A (k i) (τ (left e i))) =
      select p (positions e σ k) * select q (positions e τ k) := by
  rw [Finset.prod_mul_distrib]
  have he (i : Fin a) : T N A (k i) (τ (left e i)) =
      C ((if positions e τ k i = N-1 then 1 else 0) + probe ℂ A (positions e τ k i)) := by
    rw [T_entry hA, add_comm (k i).val]
    rfl
  simp_rw [he]
  rw [← map_prod, ← top_test q (positions e τ k) (N-1)]
  exact entry_separated p q (positions e σ k) _

end FQHEResearch.Laughlin.Boson
