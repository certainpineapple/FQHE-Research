import FQHEResearch.ChargedC01Denominator
import FQHEResearch.ChargedC01Saturation
import FQHEResearch.ChargedC01Roots

/-! Division by the common clearing polynomial recovers both the
original flux cap and membership in the unrestricted row span. -/

open MvPolynomial Finset
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02DegreeBudget JainA02FluxBasis JainA05LocalRows

variable {q p r M : ℕ} {S : Finset ℂ}

theorem denom_degree (i : Fin (q+1)) : S.card ≤ degreeOf i (denom q S) := by
  classical
  letI : NoZeroDivisors (P q) := finiteMvPolynomial_noZeroDivisors ℂ _
  have hn (i : Fin (q+1)) (T : Finset ℂ) : (∏ z ∈ T, (X i - C z : P q)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun z _ => (linear_prime i z).ne_zero
  rw [denom,← mul_prod_erase _ _ (mem_univ i),
    degree_mul_exact _ _ _ (hn i S) (prod_ne_zero_iff.mpr fun j _ => hn j S)]
  apply le_trans _ (Nat.le_add_right _ _)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    rw [card_insert_of_not_mem hz,prod_insert hz,degree_mul_exact _ _ _
      (linear_prime i z).ne_zero (hn i T)]
    have hd := degreeOf_add_le i (X i - C z : P q) (C z)
    rw [sub_add_cancel,degreeOf_X,if_pos rfl,degreeOf_C] at hd
    omega

theorem divide_bound (hs : 0 ∉ S) (f : P q) (hf : denom q S * f ∈ FluxSpace q (M + S.card)) :
    f ∈ FluxSpace q M := by
  by_cases hz : f = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hn : denom q S ≠ 0 := fun he => denom_const hs (by rw [he,map_zero])
  intro i
  have hi := hf i
  rw [degree_mul_exact _ _ _ hn hz] at hi
  have hd := denom_degree (S:=S) i
  omega

theorem divide_state (hp : 1 ≤ p) (hs : 0 ∉ S) (t : Args r) {m : Marks q r}
    (hm : Distinct m) (d : Fin (q+1) → Row)
    (hc : ∀ u, state p S t m d u ∈ FluxSpace q (M + S.card)) :
    ∃ f ∈ (U q p ⊓ FluxSpace q M : Submodule ℂ (P q)),
      Extracts (jet r) (state p S t m d) (denom q S * f) := by
  obtain ⟨y,hy⟩ := (state_family p S t m d).extract (jet r)
  obtain ⟨f,rfl⟩ := denom_dvd S (fun _ hz => state_all_roots hp hz hm d hy)
  refine ⟨f,⟨saturation hp (denom_sym S) (denom_const hs) ?_,divide_bound hs f (hy.mem hc)⟩,hy⟩
  exact hy.mem fun u => Submodule.smul_mem _ _ (localDet_mem _ _)

end FQHEResearch.ChargedC01
