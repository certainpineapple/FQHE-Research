import FQHEResearch.PairedH03Reference
import FQHEResearch.PairedH03Select
import FQHEResearch.PairedH03Valuation

/-! A compatible leading coefficient for every nonzero bounded input. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

open SingleHole

variable {Q : Poly (PairVar a b)}

theorem reference_value (u : Fin b → Fin a) (S : Finset (Fin b)) (z : Fin a → ℂ)
    (Q : Poly (PairVar a b)) :
    (eval₂Hom Polynomial.C (shift z ∘ reference u S) Q).coeff 0 = eval z (place u Q) := by
  rw [place,eval_rename]
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q h g => rw [map_add,map_add,Polynomial.coeff_add,h,g]
  | mul_X p i h =>
    have hc : ∀ f g : Polynomial ℂ, (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
      intros; simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [map_mul,map_mul,hc,h,eval₂Hom_X',eval_X,Function.comp_apply,shift_coeff]
    cases i <;> rfl

theorem leading_exists (ht : t ≠ 0) (hs : R + b/2 < a)
    (hd : ∀ i, degreeOf (.inr i) Q ≤ R) (hn : Q ≠ 0) :
    ∃ (K L : Finset (Fin a)) (v : PairVar a b → Fin a × Bool) (z : Fin a → ℂ),
      Fits v (blueSet a b) K L ∧ min b (a-R) ≤ K.card ∧ K.card + L.card = b ∧
      Starts (2*L.card) (atSlots t z v Q) := by
  obtain ⟨u,hu,hq⟩ := complete_nodes hd hs hn
  obtain ⟨S,K,L,hf,hk,hb⟩ := hu.fits
  obtain ⟨z,hz,he⟩ := select_centers hq
  refine ⟨K,L,_,z,hf,hk,hb,?_⟩
  have h : 1+(t/2-1) ≠ 0 := by
    rw [show 1+(t/2-1) = t/2 by ring]
    exact div_ne_zero ht (by norm_num)
  have hg := starts_zero (ne_of_eq_of_ne (reference_value u S z Q) he)
  exact (hf.starts hz h).mul hg

end FQHEResearch.PairedH03
