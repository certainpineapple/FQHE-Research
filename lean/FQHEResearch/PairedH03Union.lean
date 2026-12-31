import FQHEResearch.PairedH03Dimensions

/-! Elementary functions of a disjoint union, over the physical coefficient ring. -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset MvPolynomial

variable {I J K : Type} [Fintype I] [Fintype J]

def elemAlong (f : I → K) (d : ℕ) := rename f (esymm I ℂ d)

def factors (f : I → K) : PowerSeries (Poly K) :=
  ∏ i, (1 + PowerSeries.C (Poly K) (X (f i)) * PowerSeries.X)

theorem elemAlong_zero (f : I → K) : elemAlong f 0 = 1 := by
  rw [elemAlong,esymm_zero,map_one]

theorem factors_coeff (f : I → K) (j : ℕ) :
    PowerSeries.coeff (Poly K) j (factors f) = elemAlong f j := by
  classical
  unfold factors elemAlong esymm
  rw [prod_one_add,map_sum,map_sum]
  have h (t : Finset I) :
      PowerSeries.coeff (Poly K) j (∏ i ∈ t, PowerSeries.C (Poly K) (X (f i)) * PowerSeries.X) =
        if j = t.card then ∏ i ∈ t, X (f i) else 0 := by
    rw [prod_mul_distrib,prod_const,← map_prod,PowerSeries.coeff_C_mul_X_pow]
  simp_rw [h,map_prod,rename_X]
  rw [← sum_filter]
  congr 1
  ext t
  simp [eq_comm]

theorem elemAlong_union (e : I ≃ J ⊕ K) (d : ℕ) [Fintype K] :
    elemAlong e d = ∑ p ∈ antidiagonal d,
      elemAlong (Sum.inl : J → J ⊕ K) p.1 * elemAlong (Sum.inr : K → J ⊕ K) p.2 := by
  have he : factors e = factors (Sum.inl : J → J ⊕ K) * factors (Sum.inr : K → J ⊕ K) := by
    unfold factors
    rw [Equiv.prod_comp e (fun i => 1 + PowerSeries.C (Poly (J ⊕ K)) (X i) * PowerSeries.X),
      Fintype.prod_sum_type]
  rw [← factors_coeff, he,PowerSeries.coeff_mul]
  simp_rw [factors_coeff]

theorem elemAlong_comp {L : Type} (f : I → K) (g : K → L) (d : ℕ) :
    rename g (elemAlong f d) = elemAlong (g ∘ f) d := by
  rw [elemAlong,elemAlong,rename_rename]

end FQHEResearch.PairedH03
