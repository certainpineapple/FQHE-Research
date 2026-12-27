import FQHEResearch.ChargedB01PowerResidueLinear
import FQHEResearch.ChargedDoubleCopyLocalRow

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerResidueLocalRow_basis_expand {a n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (r : Fin 2 × Fin a)
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedPowerResidueLocalRow κ c₀ W N i r.1
      ((MvPolynomial.X (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)^r.2.val*chargedYCopy H) =
    MvPolynomial.C κ*chargedLiftRow (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) W*
      chargedLiftRow (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) (chargedBasisF r)*chargedYCopy H+
      chargedPowerClearedMixed c₀ (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) (chargedDoubleSlot (n+1) i 1 : Fin (chargedDoubleDim n+1+1))
        (chargedLiftRow (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) W)
        (chargedLiftRow (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) N)
        (chargedLiftRow (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1))
          (chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r))*chargedYCopy H) := by
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  have hX : chargedLiftRow x (X : ℂ[X])=MvPolynomial.X x := by simp [chargedLiftRow]
  have h0 : chargedLiftRow x (0 : ℂ[X])=0 := by simp [chargedLiftRow]
  dsimp only [x] at hX h0
  by_cases hb : r.1=0
  · simp only [chargedPowerResidueLocalRow,hb,if_pos rfl,if_true,chargedBasisF,chargedBasisG,
      chargedPhysicalRowB,chargedLiftRow_sub,chargedLiftRow_mul,chargedLiftRow_Xpow,
      h0,hX,zero_sub]
    have hn (p : ℂ[X]) : chargedLiftRow (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) (-p) = -chargedLiftRow (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) p := by simp [chargedLiftRow]
    simp only [hn,chargedLiftRow_mul,hX,chargedLiftRow_Xpow,mul_assoc,neg_mul]
  · simp only [chargedPowerResidueLocalRow,hb,if_false,if_true,chargedBasisF,chargedBasisG,
      chargedPhysicalRowB,chargedLiftRow_sub,chargedLiftRow_mul,chargedLiftRow_Xpow,
      h0,hX,mul_zero,sub_zero,zero_mul,zero_add,add_zero]

theorem chargedPowerReverseCollapse_basis_row {a n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (r : Fin 2 × Fin a)
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedReverseCollapse i (chargedPowerResidueLocalRow κ c₀ W N i r.1
      ((MvPolynomial.X (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)^r.2.val*chargedYCopy H)) =
      chargedYCopy (chargedPowerClearedRow κ c₀ i W N (chargedBasisF r) (chargedBasisG r) H) := by
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  have hxy : x≠y := chargedDoubleSlot_xy_ne _ i
  let B := chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)
  rw [chargedPowerResidueLocalRow_basis_expand]
  change chargedReverseCollapse i
    (MvPolynomial.C κ*chargedLiftRow x W*chargedLiftRow x (chargedBasisF r)*chargedYCopy H+
      chargedPowerClearedMixed c₀ x y (chargedLiftRow x W) (chargedLiftRow x N)
        (chargedLiftRow x B*chargedYCopy H)) =
    chargedYCopy (chargedLiftRow i W*(MvPolynomial.C κ*chargedLiftRow i (chargedBasisF r)-
      MvPolynomial.C c₀*chargedLiftRow i B.derivative)*H+
      chargedLiftRow i W*chargedLiftRow i B*chargedPartial i H+
      chargedLiftRow i N*chargedLiftRow i B*H)
  simp only [chargedPowerClearedMixed,chargedPartial_mul,chargedPartial_lift_same,
    chargedPartial_lift_other y x hxy,chargedPartial_YCopy_x,chargedPartial_YCopy_y,
    zero_mul,mul_zero,zero_add,add_zero,map_add,map_mul,map_sub,map_neg,
    chargedReverseCollapse_lift_x,chargedReverseCollapse_YCopy,chargedYCopy_lift]
  have hc (c : ℂ) : chargedReverseCollapse i (MvPolynomial.C c)=MvPolynomial.C c := by
    simp [chargedReverseCollapse]
  have hyc (c : ℂ) : chargedYCopy (n:=n) (MvPolynomial.C c)=MvPolynomial.C c := by
    simp [chargedYCopy]
  have hl (p : ℂ[X]) : chargedReverseCollapse i (chargedLiftRow x p)=chargedLiftRow y p := chargedReverseCollapse_lift_x i p
  have hx : chargedPartial x (chargedYCopy H)=0 := chargedPartial_YCopy_x i H
  have hy : chargedPartial y (chargedYCopy H)=chargedYCopy (chargedPartial i H) := chargedPartial_YCopy_y i H
  simp only [hx,hy,map_zero,zero_mul,mul_zero,sub_zero,zero_add,add_zero,hl,chargedReverseCollapse_YCopy,hc,hyc]
  dsimp only [y]
  ring

end FQHEResearch
