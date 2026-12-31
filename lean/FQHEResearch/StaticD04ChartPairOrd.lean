import FQHEResearch.StaticD04AllOrderJet
import FQHEResearch.StaticD03JetSigns

/-! Exact ordinary pair polynomial coefficient for arbitrary
exponents, including above-degree zero (no negative-power assumption).
Connects the original Chart.signs to the literal D05 pair coordinate. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane MvPolynomial
open StaticD03.Chart
noncomputable section

theorem complex_shifted_product (w : ℂ) (a b k : ℕ) :
    ((Polynomial.C w-Polynomial.X)^a *
      (Polynomial.C w+Polynomial.X)^b).coeff k =
      (signs a b k:ℂ) * w^(a+b-k) := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    signs]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_natCast,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj=>?_
  have h₁ := shifted_power w (-1:ℂ) a j
  have h₂ := shifted_power w (1:ℂ) b (k-j)
  simp only [map_neg,map_one,neg_mul,one_mul,← sub_eq_add_neg,
    one_pow,mul_one] at h₁ h₂
  rw [h₁,h₂]
  by_cases ha : j≤a
  · by_cases hb : k-j≤b
    · have := Finset.mem_range.mp hj
      rw [show a+b-k=a-j+(b-(k-j)) by omega,pow_add]
      push_cast
      ring
    · simp [Nat.choose_eq_zero_of_lt (show b<k-j by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show a<j by omega)]

variable {s : ℕ}

theorem pair_ord_away {i j k : Fin s} (hi : k≠i) (hj : k≠j)
    (z : Fin s → ℂ) :
    pairOrd i j z (X k)=Polynomial.C (z k) := by
  simp [pairOrd,pairPointOrd,hi,hj]

theorem pair_ord_local {i j : Fin s} (hne : i≠j)
    (z : Fin s → ℂ) (a b k : ℕ)
    (T : Finset (Fin s)) (hi : i∉T) (hj : j∉T) (d : Fin s → ℕ) :
    pairOrdJet i j z k ((X i^a*X j^b)*(∏ r∈T,X r^d r)) =
      (signs a b k:ℂ)*z i^(a+b-k)*(∏ r∈T,z r^d r) := by
  have ht : pairOrd i j z (∏ r∈T,X r^d r)=
      Polynomial.C (∏ r∈T,z r^d r) := by
    simp only [map_prod,map_pow]
    refine Finset.prod_congr rfl fun r hr=>?_
    have hir : r≠i := fun he=>hi (by simpa [he] using hr)
    have hjr : r≠j := fun he=>hj (by simpa [he] using hr)
    rw [pair_ord_away hir hjr]
  have h₁ : pairOrd i j z (X i)=Polynomial.C (z i)-Polynomial.X := by
    simp [pairOrd,pairPointOrd]
  have h₂ : pairOrd i j z (X j)=Polynomial.C (z i)+Polynomial.X := by
    simp [pairOrd,pairPointOrd,hne.symm]
  unfold pairOrdJet
  rw [map_mul,map_mul,map_pow,map_pow,h₁,h₂,ht,Polynomial.coeff_mul_C,
    complex_shifted_product]
  <;> ring

end
end FQHEResearch.StaticD05.ChartBinding
