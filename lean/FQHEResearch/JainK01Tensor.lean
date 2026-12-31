import FQHEResearch.JainA02FluxBasis
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Paper II, (B.1). Tensor products of monomial matrices on actual
polynomial inputs. Outputs are coefficient functions without a cap. -/

open MvPolynomial Function
namespace FQHEResearch.JainK01Tensor
open FQHEResearch.JainA02RelativeIdeal

abbrev Index (N : ℕ) := Fin (N+1)
abbrev Exp (N : ℕ) := Index N → ℕ
abbrev Coeffs (N : ℕ) := Exp N → ℂ
abbrev MatrixRow := ℕ → ℕ → ℂ

variable {N : ℕ}

noncomputable def exponent (x : Exp N) : Index N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm x

noncomputable def coordinates (N : ℕ) : P N →ₗ[ℂ] Coeffs N where
  toFun f x := coeff (exponent x) f
  map_add' _ _ := funext fun _ => coeff_add _ _ _
  map_smul' _ _ := funext fun _ => coeff_smul _ _ _

theorem coordinates_inj (N : ℕ) : Injective (coordinates N) := by
  intro f g h
  ext d
  have he : exponent (N:=N) d = d := by ext i; rfl
  rw [← he]
  exact congrFun h d

noncomputable def applyRows (R : Index N → MatrixRow) : P N →ₗ[ℂ] Coeffs N :=
  Finsupp.linearCombination ℂ (fun (d : Index N →₀ ℕ) (x : Exp N) => ∏ i, R i (d i) (x i))

theorem apply_monomial (R : Index N → MatrixRow) (d : Index N →₀ ℕ) (c : ℂ) (x : Exp N) :
    applyRows R (monomial d c) x = c * ∏ i, R i (d i) (x i) := by
  unfold applyRows
  change Finsupp.linearCombination ℂ (fun (e : Index N →₀ ℕ) (y : Exp N) =>
    ∏ i, R i (e i) (y i)) (Finsupp.single d c) x = _
  rw [Finsupp.linearCombination_single]
  rfl

theorem apply_sum (R : Index N → MatrixRow) (f : P N) (x : Exp N) :
    applyRows R f x = ∑ d ∈ f.support, coeff d f * ∏ i, R i (d i) (x i) := by
  conv_lhs => rw [← support_sum_monomial_coeff f]
  rw [map_sum,Finset.sum_apply]
  simp only [apply_monomial]

theorem apply_update (R : Index N → MatrixRow) (i : Index N) (A : MatrixRow)
    (d : Index N →₀ ℕ) (c : ℂ) (x : Exp N) :
    applyRows (update R i A) (monomial d c) x =
      A (d i) (x i) * (c * ∏ j ∈ Finset.univ.erase i, R j (d j) (x j)) := by
  rw [apply_monomial,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),update_self,mul_left_comm]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

noncomputable def tensor (f : P N) :
    MultilinearMap ℂ (fun _ : Index N => MatrixRow) (Coeffs N) := by
  refine MultilinearMap.mk' (fun R => applyRows R f) ?_ ?_
  · intro R i a b
    dsimp only
    induction f using MvPolynomial.induction_on' with
    | add _ _ h k => rw [map_add,h,k,map_add,map_add]; abel
    | monomial d c =>
      funext x
      simp only [Pi.add_apply,apply_update,add_mul]
  · intro R i c a
    dsimp only
    induction f using MvPolynomial.induction_on' with
    | add _ _ h k => rw [map_add,h,k,map_add,smul_add]
    | monomial d z =>
      funext x
      simp only [Pi.smul_apply,apply_update,smul_eq_mul,mul_assoc]

theorem tensor_apply (f : P N) (R : Index N → MatrixRow) :
    tensor f R = applyRows R f := rfl

theorem apply_rename (σ : Equiv.Perm (Index N)) (R : Index N → MatrixRow) (f : P N)
    (x : Exp N) :
    applyRows R (rename σ f) x = applyRows (R ∘ σ) f (x ∘ σ) := by
  induction f using MvPolynomial.induction_on' with
  | add _ _ h k => simp only [map_add,Pi.add_apply,h,k]
  | monomial d c =>
    rw [rename_monomial,apply_monomial,apply_monomial,← Equiv.prod_comp σ]
    simp only [Finsupp.mapDomain_apply σ.injective,Function.comp_apply]

end FQHEResearch.JainK01Tensor
