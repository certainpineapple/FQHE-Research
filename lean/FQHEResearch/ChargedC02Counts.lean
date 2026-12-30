import FQHEResearch.ChargedC02Union
import FQHEResearch.ChargedC02Holes
import FQHEResearch.ChargedC01Count

/-! Dimension comparisons for the capped physical spaces. The extra
states replace the two-element subsets by two-element multisets. -/

namespace FQHEResearch.ChargedC02
open ChargedC01 JainA02RelativeIdeal JainA02FluxBasis ManyHoles

variable {p : ℕ}

theorem capped_dim {q k : ℕ} {I : Type} [Fintype I] (v : I → capped p k q)
    (hv : LinearIndependent ℂ v) : Fintype.card I ≤ Module.finrank ℂ (capped p k q) := by
  letI : FiniteDimensional ℂ (FluxSpace q (p*q+k)) :=
    (fluxCoeffEquiv q _).symm.finiteDimensional
  have hw : capped p k q ≤ FluxSpace q (p*q+k) := inf_le_right
  letI : FiniteDimensional ℂ (capped p k q) :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective hw)
  exact hv.fintype_card_le_finrank

theorem one_count (s : ℕ) (hp : 1 ≤ p) :
    count s 1 ≤ Module.finrank ℂ (W s 1 p) := by
  have he : count s 1 = distinctCount s 1 := by
    simp [count,distinctCount,Finset.sum_range_succ,term,symCount]
  rw [he]
  exact W_bound s 1 hp

theorem count_shift (s : ℕ) : count s 2 = distinctCount s 2 + s := by
  simp only [count,distinctCount,Finset.sum_range_succ,Finset.sum_range_zero,term,symCount,
    Nat.choose_zero_right,Nat.choose_one_right,Nat.add_sub_cancel,Nat.sub_self]
  rw [show s+2-1 = s+1 by omega,show (s+1).choose 2 = s + s.choose 2 by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]]
  simp only [Nat.choose_one_right,Nat.mul_one]
  omega

theorem two_count (s : ℕ) (hp : 1 ≤ p) :
    count s 2 ≤ Module.finrank ℂ (W s 2 p) := by
  obtain ⟨T,hc,ht⟩ := enough_poles s
  obtain ⟨v,hv⟩ := joined hp (show T.card+2 = mu s 2 by rw [hc,mu]) ht
  have hl := capped_dim v hv
  have hq : width (mu s 2)+1 = q s 2 := by rw [width_eq,mu,q]; omega
  rw [Fintype.card_sum,Fintype.card_coe,hq,count_labels s 2 hc,hc,← count_shift] at hl
  exact hl

end FQHEResearch.ChargedC02
