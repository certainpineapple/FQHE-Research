import FQHEResearch.ChargedB02PowerOrdered

namespace FQHEResearch.PowerQP
open MvPolynomial

local macro "linearFace" q:ident w:ident : tactic => `(tactic| (
  have h01 : (1 : Fin ($q+3)) ≠ 0 := one_ne_zero
  have h02 : (2 : Fin ($q+3)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have h12 : (2 : Fin ($q+3)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hz (i : Fin ($q+3)) : chargedPartial i (0 : MvPolynomial (Fin ($q+3)) ℂ) = 0 := by
    simpa using chargedPartial_C i 0
  have ho (i : Fin ($q+3)) : chargedPartial i (1 : MvPolynomial (Fin ($q+3)) ℂ) = 0 := by
    simpa using chargedPartial_C i 1
  simp only [ordered,chargedSecondRowAt_zero_C]
  simp only [chargedSecondRowAt,chargedRowAt,chargedTripleLocalDelta,chargedPartial_add,
    chargedPartial_mul,chargedPartial_sub,chargedPartial_X,h01,h02,h12,h01.symm,h02.symm,
    h12.symm,if_false,if_true,hz,ho,chargedPartial_lift_other _ _ h01,
    chargedPartial_lift_other _ _ h02,chargedPartial_lift_other _ _ h12,
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,map_add,map_sub,map_mul,map_zero,
    map_neg,map_ofNat,map_one,chargedTripleSpecialize_X0,chargedTripleSpecialize_X1,chargedTripleSpecialize_X2,
    sub_self,chargedTripleSpecialize_lift $q $w _ (chargedTripleSpecialize_X0 $q $w),
    chargedTripleSpecialize_lift $q $w _ (chargedTripleSpecialize_X1 $q $w),
    chargedTripleSpecialize_lift $q $w _ (chargedTripleSpecialize_X2 $q $w)]
  try norm_num
  ring
  ))

set_option maxHeartbeats 900000 in
theorem linear_high_0 (q : ℕ) (w : ℂ) (A B D E J K L : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleSpecialize q w (ordered q J K L A B 0 D E 0 (chargedTripleLocalDelta q * H)) =
      C (2 * L.eval w) *
        (C (A.eval w * E.eval w - D.eval w * B.eval w)*chargedTripleSpecialize q w H +
         C (B.eval w * E.eval w)*
          (chargedTripleSpecialize q w (chargedPartial 1 H) -
           chargedTripleSpecialize q w (chargedPartial 2 H))) := by
  linearFace q w

set_option maxHeartbeats 900000 in
theorem linear_high_1 (q : ℕ) (w : ℂ) (A B D E J K L : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleSpecialize q w (ordered q A B 0 J K L D E 0 (chargedTripleLocalDelta q * H)) =
      C (-2 * L.eval w) *
        (C (A.eval w * E.eval w - D.eval w * B.eval w)*chargedTripleSpecialize q w H +
         C (B.eval w * E.eval w)*
          (chargedTripleSpecialize q w (chargedPartial 0 H) -
           chargedTripleSpecialize q w (chargedPartial 2 H))) := by
  linearFace q w

set_option maxHeartbeats 900000 in
theorem linear_high_2 (q : ℕ) (w : ℂ) (A B D E J K L : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleSpecialize q w (ordered q A B 0 D E 0 J K L (chargedTripleLocalDelta q * H)) =
      C (2 * L.eval w) *
        (C (A.eval w * E.eval w - D.eval w * B.eval w)*chargedTripleSpecialize q w H +
         C (B.eval w * E.eval w)*
          (chargedTripleSpecialize q w (chargedPartial 0 H) -
           chargedTripleSpecialize q w (chargedPartial 1 H))) := by
  linearFace q w

end FQHEResearch.PowerQP
