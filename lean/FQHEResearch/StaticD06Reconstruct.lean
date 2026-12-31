import FQHEResearch.StaticD06Grid
import FQHEResearch.StaticD05Faithful

/-! Reconstruction and Parseval in one full Jacobi chart. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

theorem vanishing_coeff {M : ℕ} (t : I) {f : P 4} (hf : Relative 4 M f)
    (hz : ∀ a ∈ grid M, coefficient M t f a = 0) : f = 0 := by
  have all (g : P 4) (h : InChart t M g) : pairing M g f = 0 := by
    induction h generalizing f with
    | zero => rw [pairing,map_zero,inner_zero_left,zero_div]
    | atom n j k =>
      have ht := hz (j,k) (mem_grid.mpr (show j+k ≤ k+j+n by omega))
      rw [coefficient,basis,pairing_left,raw,show count (k+j+n) (t,j,k) = n by
        unfold count; dsimp; omega] at ht
      exact (mul_eq_zero.mp ht).resolve_left (star_ne_zero.mpr
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (root_pos _ _).ne')))
    | scale a h ih =>
      rw [pairing_left,ih hf hz,mul_zero]
    | add _ _ ih ik =>
      rw [pairing,map_add,inner_add_left,add_div]
      exact (congrArg₂ (· + ·) (ih hf hz) (ik hf hz)).trans (zero_add _)
  have hv := all f (in_chart t hf)
  rw [pairing_self,Complex.ofReal_eq_zero,fockMass,div_eq_zero_iff] at hv
  have he := hv.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact tensor_faithful hf (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem reconstruct {M : ℕ} (t : I) {f : P 4} (hf : Relative 4 M f) :
    expand M t (coefficient M t f) = f := by
  apply sub_eq_zero.mp
  apply vanishing_coeff t ((expand_relative _ _ _).sub hf)
  intro a ha
  have h (g h : P 4) :
      coefficient M t (g-h) a = coefficient M t g a - coefficient M t h a := by
    rw [coefficient,coefficient,coefficient,pairing,map_sub,inner_sub_right,sub_div]
    rfl
  rw [h,expand_coeff _ _ ha,sub_self]

theorem parseval {M : ℕ} (t : I) {f : P 4} (hf : Relative 4 M f) :
    fockMass M f = ∑ a ∈ grid M, ‖coefficient M t f a‖^2 := by
  apply Complex.ofReal_injective
  rw [← pairing_self,Complex.ofReal_sum]
  conv => lhs; arg 2; rw [← reconstruct t hf]
  rw [expand,← pairing_swap,pairing_sum,star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pairing_swap,pairing_left,← coefficient,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.sq_norm]

end
end FQHEResearch.StaticD06
