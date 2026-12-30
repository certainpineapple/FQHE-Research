import FQHEResearch.LaughlinE05Coordinates

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
open FQHEResearch.LaughlinE04 (Capped)
noncomputable section

variable {R : Type} [CommRing R] {E H : PowerSeries R} {r a k : ℕ}

/-- EG' + rE'G = 0 in coefficient form for G = H^r. -/
theorem euler_recurrence (he : E*H = 1) (hc : Capped E a)
    (hr : 0 < r) (hk : a ≤ k) :
    ∑ i ∈ range (a+1), ((k+(r-1)*i : ℕ) : R) * coeff R i E *
      coeff R (k-i) (H^r) = 0 := by
  cases r with
  | zero => omega
  | succ s =>
    have hp : E * H^(s+1) = H^s := by rw [pow_succ', ← mul_assoc,he,one_mul]
    have hm := reduced_coeff_mul he s 0 k
    rw [reduced,Nat.cast_zero,map_zero,zero_mul,zero_sub,neg_mul,map_neg,
      Nat.mul_zero,Nat.zero_add,← hp] at hm
    have he' : Capped (X * derivative R E) a := by
      intro i hi
      rw [euler_coeff,hc i hi,mul_zero]
    rw [capped_convolution he' _ hk, capped_convolution hc _ hk,
      mul_neg,neg_eq_iff_add_eq_zero, mul_sum,mul_sum, ← sum_add_distrib] at hm
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hm
    rw [euler_coeff,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul]
    ring

variable {K : Type} [Field K]

def factor (K : Type) [Field K] (a r k i : ℕ) : Coord K :=
  ((k+(r-1)*i : ℕ) : Coord K) * elem K a i

theorem recurrence (K : Type) [Field K] (hr : 0 < r) (hk : a ≤ k) :
    ∑ i ∈ range (a+1), factor K a r k i * gen K a r (k-i) = 0 := by
  simpa only [factor,gen,coeff_seriesE] using
    euler_recurrence (inverse_series K a) (seriesE_capped K a) hr hk

theorem reverse_recurrence (K : Type) [Field K] (hr : 0 < r) (a u : ℕ) :
    ∑ j ∈ range (a+1), factor K a r (u+a) (a-j) * gen K a r (u+j) = 0 := by
  have h := recurrence K hr (show a ≤ u+a by omega)
  rw [← sum_range_reflect] at h
  refine Eq.trans (sum_congr rfl fun i hi => ?_) h
  have := mem_range.mp hi
  rw [Nat.add_sub_cancel, show u+a-(a-i)=u+i by omega]

theorem factor_zero (K : Type) [Field K] (a r k : ℕ) : factor K a r k 0 = k := by
  simp [factor]

theorem factor_last (K : Type) [Field K] (r k : ℕ) (ha : 0 < a) :
    factor K a r k a = ((k+(r-1)*a : ℕ) : Coord K) * MvPolynomial.X a := by
  simp [factor,elem,ha.ne']

end
end FQHEResearch.LaughlinE05
