import FQHEResearch.ChargedB03Fusion

/-! The leading form at w=0 after one more pair is known to vanish.
Use three scalar indices to compute just the four coefficients needed
for the change of basis. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal

noncomputable def take (v x y : ℕ) (F : P 2) := coeff (idx v x y) F

noncomputable def shape (A B : ℂ) : P 2 :=
  X 0^6 * X 1^2 * X 2^2 * (X 1-X 0)^2 * (X 2-X 0)^2 * (X 2-X 1)^2 *
    (X 0 * (X 0 * C A) + X 0 * (X 1 * C B) + X 0 * (X 2 * C B) -
      X 1 * (X 2 * C (2*B)))

variable (v x y : ℕ) (F G : P 2)

theorem take_add : take v x y (F+G) = take v x y F + take v x y G := coeff_add _ _ _

theorem take_sub : take v x y (F-G) = take v x y F - take v x y G := by simp only [take,coeff_sub]

theorem take_C (c : ℂ) : take v x y (C c) = if v=0 ∧ x=0 ∧ y=0 then c else 0 := by
  have he : (0:TriExp) = idx v x y ↔ v=0 ∧ x=0 ∧ y=0 := by
    constructor
    · intro h
      exact ⟨DFunLike.congr_fun h.symm 0,DFunLike.congr_fun h.symm 1,DFunLike.congr_fun h.symm 2⟩
    rintro ⟨rfl,rfl,rfl⟩
    ext i
    fin_cases i <;> rfl
  simp only [take,coeff_C,he]

theorem take_X0 : take v x y (X 0 * F) =
    if v = 0 then 0 else take (v-1) x y F := by
  have he : idx v x y - Finsupp.single 0 1 = idx (v-1) x y := by
    ext i
    fin_cases i <;> simp [idx,Finsupp.single_apply]
  simp only [take,coeff_X_mul',he,Finsupp.mem_support_iff]
  change (if v ≠ 0 then _ else _) = _
  rw [ite_not]

theorem take_X1 : take v x y (X 1 * F) =
    if x = 0 then 0 else take v (x-1) y F := by
  have he : idx v x y - Finsupp.single 1 1 = idx v (x-1) y := by
    ext i
    fin_cases i <;> simp [idx,Finsupp.single_apply]
  simp only [take,coeff_X_mul',he,Finsupp.mem_support_iff]
  change (if x ≠ 0 then _ else _) = _
  rw [ite_not]

theorem take_X2 : take v x y (X 2 * F) =
    if y = 0 then 0 else take v x (y-1) F := by
  have he : idx v x y - Finsupp.single 2 1 = idx v x (y-1) := by
    ext i
    fin_cases i <;> simp [idx,Finsupp.single_apply]
  simp only [take,coeff_X_mul',he,Finsupp.mem_support_iff]
  change (if y ≠ 0 then _ else _) = _
  rw [ite_not]

theorem shape_coeff (A B : ℂ) :
    take 6 5 7 (shape A B) = -2*B ∧ take 6 6 6 (shape A B) = 4*B ∧
    take 9 2 7 (shape A B) = B ∧ take 12 2 4 (shape A B) = A := by
  have he (z : P 2) : z^6 = z * (z * (z * (z * (z * z)))) := by ring
  simp only [shape,he,pow_two,mul_assoc,sub_mul,take_add,take_sub,take_X0,take_X1,take_X2,take_C,
    Nat.reduceSub,Nat.succ_ne_zero,if_false,if_true,true_and,false_and,and_true,and_false,
    zero_sub,sub_zero,zero_add,add_zero]
  norm_num
  all_goals repeat' first | apply And.intro | ring1

end FQHEResearch.SingleHole.Six
