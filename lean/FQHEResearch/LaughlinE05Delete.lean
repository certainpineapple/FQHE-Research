import FQHEResearch.LaughlinE05Cofactor

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
open FQHEResearch.LaughlinE04 (P delta forward back forward_back)
noncomputable section

variable {a : ℕ}

theorem delete_series (i : Fin (a+1)) :
    map (MvPolynomial.rename (R := ℝ) i.succAbove).toRingHom
      (complete MvPolynomial.X) =
      forward (MvPolynomial.X i) * complete MvPolynomial.X := by
  rw [complete_map,complete,complete,Fin.prod_univ_succAbove
    (fun j : Fin (a+1) => back (MvPolynomial.X j : P (a+1))) i,← mul_assoc,
    forward_back,one_mul]
  simp [Function.comp_def]

theorem delete_row (i : Fin (a+1)) (r k : ℕ) :
    MvPolynomial.rename i.succAbove (symG a r k).val =
      coeff (P (a+1)) k ((forward (MvPolynomial.X i))^r * complete MvPolynomial.X ^ r) := by
  let f := (MvPolynomial.rename (R := ℝ) i.succAbove).toRingHom
  change f ((incl a).toRingHom (coeff _ k (symH a ^ r))) = _
  rw [← coeff_map,map_pow,map_symH,← coeff_map,map_pow]
  unfold f
  rw [delete_series,mul_pow]

theorem coeff_forward_pow {R : Type} [CommRing R] (x : R) (r j : ℕ) :
    coeff R j ((forward x)^r) = x^j * ((-1)^j * (r.choose j : R)) := by
  have h : forward x = rescale x (1-X) := by
    rw [forward,map_sub,map_one,rescale_X,mul_comm]
  rw [h,← map_pow,coeff_rescale,coeff_one_sub_pow]

theorem delete_formula (i : Fin (a+1)) (r k : ℕ) :
    MvPolynomial.rename i.succAbove (symG a r k).val =
      ∑ d ∈ range (r+1), if d ≤ k then
        MvPolynomial.X i ^ d * ((-1)^d * (r.choose d : P (a+1))) *
          (symG (a+1) r (k-d)).val else 0 := by
  rw [delete_row,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,← sum_filter]
  have he : (range (r+1)).filter (· ≤ k) = (range k.succ).filter (· ≤ r) := by
    ext d
    simp only [mem_filter, mem_range]
    omega
  rw [he,sum_filter]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [coeff_forward_pow]
  split
  · have hh : (symG (a+1) r (k-j)).val =
        coeff (P (a+1)) (k-j) (complete MvPolynomial.X ^ r) := by
      change (incl (a+1)).toRingHom _ = _
      rw [symG,← coeff_map,map_pow,map_symH]
    rw [hh]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end
end FQHEResearch.LaughlinE05
