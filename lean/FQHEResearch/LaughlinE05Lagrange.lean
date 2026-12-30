import FQHEResearch.LaughlinE05Cofactor

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
open FQHEResearch.LaughlinE04 (P delta elementary cap_elementary Capped
  forward back forward_back coeff_back)
noncomputable section

variable {a : ℕ}

def laplaceSeries (a : ℕ) : PowerSeries (P (a+1)) :=
  ∑ i : Fin (a+1), C _ (cofactor i) * back (MvPolynomial.X i)

theorem coeff_laplace (a p : ℕ) :
    coeff _ p (laplaceSeries a) = laplace a p := by
  simp only [laplaceSeries,laplace,map_sum,coeff_C_mul,coeff_back]

theorem elementary_back {R : Type} [CommRing R] (x : Fin (a+1) → R) (i : Fin (a+1)) :
    elementary x * back (x i) = elementary (x ∘ i.succAbove) := by
  rw [elementary,Fin.prod_univ_succAbove _ i,mul_comm (forward _),
    mul_assoc,forward_back,mul_one]
  rfl

theorem laplace_capped :
    Capped (elementary MvPolynomial.X * laplaceSeries a) a := by
  intro k hk
  rw [laplaceSeries,mul_sum,map_sum]
  apply sum_eq_zero
  intro i _
  rw [mul_left_comm,elementary_back,coeff_C_mul,cap_elementary _ _ hk,mul_zero]

theorem laplace_series_identity (a : ℕ) :
    elementary MvPolynomial.X * laplaceSeries a = C _ (delta (a+1)) * X^a := by
  ext1 k
  rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ a
  · rw [mul_comm,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · dsimp only
      rw [coeff_laplace,laplace_base hk, Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
      simp [elementary,forward,map_prod]
    · intro j hj hjk
      dsimp only
      have := mem_range.mp hj
      rw [coeff_laplace,laplace_base (by omega),if_neg (by omega),zero_mul]
  · rw [laplace_capped _ (by omega),if_neg (by omega)]

theorem laplace_value (a p : ℕ) :
    laplace a p = if a ≤ p then delta (a+1) * (symG (a+1) 1 (p-a)).val else 0 := by
  have h := congrArg (fun u => u * complete MvPolynomial.X) (laplace_series_identity a)
  dsimp only at h
  have he : elementary (MvPolynomial.X : Fin (a+1) → P (a+1)) *
      complete MvPolynomial.X = 1 := by
    rw [elementary,complete,← prod_mul_distrib]
    simp [forward_back]
  rw [mul_comm _ (laplaceSeries a),mul_assoc,he,mul_one,mul_assoc] at h
  rw [← coeff_laplace,h,coeff_C_mul,coeff_X_pow_mul']
  split
  · rw [symG_one]
    change _ = delta (a+1) * (incl (a+1)).toRingHom (coeff _ (p-a) (symH (a+1)))
    rw [← coeff_map,map_symH]
  · rw [mul_zero]

end
end FQHEResearch.LaughlinE05
