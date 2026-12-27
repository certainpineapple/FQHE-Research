import FQHEResearch.ChargedB02QPOriginalBranches
import FQHEResearch.ChargedB02QPOccupiedBlockDet

namespace FQHEResearch
open Polynomial

theorem chargedQP_degree_iff_coeff (D : ℕ) (H : ℂ[X]) :
    H.natDegree≤D ↔ chargedCoeffBound (D+1) H := by
  constructor
  · intro h i hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h
    by_contra! hn
    have h0 : H≠0 := by intro he; rw [he,natDegree_zero] at hn; omega
    have he := h H.natDegree (by omega)
    rw [coeff_natDegree] at he
    exact (leadingCoeff_ne_zero.mpr h0) he

theorem chargedQPAffineU_coeff (M : ℂ) (H : ℂ[X]) (i : ℕ) :
    (chargedQPAffineU M H).coeff i=(M-(i:ℂ))*H.coeff i := by
  cases i with
  | zero => simp [chargedQPAffineU,coeff_sub,coeff_C_mul]
  | succ i =>
    simp only [chargedQPAffineU,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.cast_succ]
    ring

theorem chargedQPAffineU_degree (M : ℕ) (H : ℂ[X])
    (hM : 1≤M) (hH : H.natDegree≤M) :
    (chargedQPAffineU (M:ℂ) H).natDegree≤M-1 := by
  apply (chargedQP_degree_iff_coeff _ _).2
  intro i hi
  rw [chargedQPAffineU_coeff]
  by_cases he : i=M
  · subst i; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i),mul_zero]

theorem chargedQP_derivative_degree (M : ℕ) (H : ℂ[X])
    (hM : 1≤M) (hH : H.natDegree≤M) :
    H.derivative.natDegree≤M-1 := by
  apply (chargedQP_degree_iff_coeff _ _).2
  intro i hi
  rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i+1)]
  ring

theorem chargedQPAffineQuadratic_degree (M : ℕ) (H : ℂ[X])
    (hM : 2≤M) (hH : H.natDegree≤M) :
    (chargedQPAffineUU (M:ℂ) H).natDegree≤M-2 ∧
    (chargedQPAffineUV (M:ℂ) H).natDegree≤M-2 ∧
    (chargedQPAffineVV H).natDegree≤M-2 := by
  have hu := chargedQPAffineU_degree M H (by omega) hH
  have hv := chargedQP_derivative_degree M H (by omega) hH
  have hc : ((M-1:ℕ):ℂ)=(M:ℂ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤M),Nat.cast_one]
  constructor
  · unfold chargedQPAffineUU
    rw [←hc]
    exact le_trans (chargedQPAffineU_degree (M-1) _ (by omega) hu) (by omega)
  constructor
  · unfold chargedQPAffineUV
    rw [←hc]
    exact le_trans (chargedQPAffineU_degree (M-1) _ (by omega) hv) (by omega)
  · unfold chargedQPAffineVV
    exact le_trans (chargedQP_derivative_degree (M-1) _ (by omega) hv) (by omega)

/-- The genuine quadratic physical row has exactly the target flux:
two homogeneous derivatives lower the degree by two, including
cancellation of the top two monomials. -/
theorem chargedQPSecondPhysicalRow_degree (P m k : ℕ) (F0 F1 F2 : ℂ[X])
    (hk : k≤P)
    (h0 : chargedCoeffBound (m+3) F0)
    (h1 : chargedCoeffBound (m+3) F1)
    (h2 : chargedCoeffBound (m+3) F2) :
    (chargedQPSecondPhysicalA (P+m+2:ℕ) F0 F1 F2*X^k+
      chargedQPSecondPhysicalB (P+m+2:ℕ) F0 F1 F2*(X^k).derivative+
      chargedB02HighestC F0 F1 F2*(X^k).derivative.derivative).natDegree≤P+m := by
  rw [←chargedQPSecondPhysicalRow_expand]
  have hb (F : ℂ[X]) (hF : chargedCoeffBound (m+3) F) :
      (F*X^k).natDegree≤P+m+2 := by
    have hn := (chargedQP_degree_iff_coeff (m+2) F).2 hF
    apply le_trans natDegree_mul_le
    rw [natDegree_X_pow]
    omega
  have hU := (chargedQPAffineQuadratic_degree (P+m+2) _ (by omega) (hb F0 h0)).1
  have hV := (chargedQPAffineQuadratic_degree (P+m+2) _ (by omega) (hb F1 h1)).2.1
  have hW := (chargedQPAffineQuadratic_degree (P+m+2) _ (by omega) (hb F2 h2)).2.2
  apply le_trans (natDegree_add_le _ _)
  apply max_le
  · exact le_trans (natDegree_add_le _ _) (max_le (by omega) (by omega))
  · omega

end FQHEResearch
