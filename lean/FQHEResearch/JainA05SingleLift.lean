import FQHEResearch.JainA05SingleLiftPower

/-! Paper I, §10. Complete the one-pair layer by orbit sums and
then remove the zero-pair error using Vandermonde divisibility. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta
open JainA05LocalRows JainA05FiveChart JainA05LocalKernel JainA05LocalOrders

variable {p : ℕ}

theorem monomial_sum (d : Index →₀ ℕ) (b : ℂ) :
    ∑ σ : Perm (Fin 3), rename (Sum.map id σ) (monomial d b) =
      b • (orbit (d (.inr 0)) (d (.inr 1)) (d (.inr 2)) * center^(d (.inl 0))) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_sum_type,orbit,
    Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,map_mul,map_pow,
    rename_X,rename_C,Sum.map_inl,Sum.map_inr,id_eq,MvPolynomial.smul_eq_C_mul]
  rw [mul_comm _ (center^_)]
  rfl

theorem symmetric_image (hp : 1 ≤ p) {T : Chart} (h : SingletonSym T) : T ∈ image p := by
  have ht : ∑ σ : Perm (Fin 3), rename (Sum.map id σ) T ∈ shifted p := by
    rw [T.as_sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    apply (shifted p).sum_mem
    intro d _
    rw [monomial_sum]
    exact (shifted p).smul_mem _ (orbit_shifted hp _ _ _ _)
  unfold SingletonSym at h
  simp only [h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ] at ht
  have hn : (Fintype.card (Perm (Fin 3)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := (shifted p).smul_mem (Fintype.card (Perm (Fin 3)) : ℂ)⁻¹ ht
  rw [inv_smul_smul₀ hn] at he
  simpa using (show center^0 * T ∈ image p from he 0)

theorem single_lift (hp : 1 ≤ p) (Q : P 4) (hQ : Residual Q) (hz : rename double Q = 0) :
    Delta 4^(p-1)*Q ∈ U 4 p := by
  obtain ⟨T,hT,hs⟩ := single_factorization hQ hz
  obtain ⟨R,hR,eR⟩ := symmetric_image hp hs
  have hsym := (residual_of_division hp (U_le_K 4 p hp hR) rfl).sym
  have he : Delta 4^(p-1)*(Q-R) ∈ U 4 p := by
    apply zero_lift hp
    · intro σ
      rw [map_sub,hQ.sym,hsym]
    · rw [map_sub,hT,eR,sub_self]
  rw [mul_sub] at he
  have H := (U 4 p).add_mem he hR
  rwa [sub_add_cancel] at H

end FQHEResearch.JainA05SingleLift