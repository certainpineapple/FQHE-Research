import FQHEResearch.JainK02Multiplier
import FQHEResearch.ChargedB02QPProductLiftCoeff
import FQHEResearch.ChargedB02QPFluxProductAction

/-! Paper II, H.7. Polynomial rows and their coefficient matrices.
The sweep is the actual product of second-order differential operators. -/

open Polynomial Equiv
namespace FQHEResearch.JainK02Sweep
open JainK01Tensor JainK01Alternant JainA02PhysicalDelta JainA02RelativeIdeal JainA08Orbit

structure Op where
  a : ℂ[X]
  b : ℂ[X]
  c : ℂ[X]

variable {q : ℕ}

noncomputable def applyOp (R : Op) (P : ℂ[X]) := chargedQPRowAction R.a R.b R.c P

noncomputable def matrix (R : Op) : MatrixRow := fun b x => (applyOp R (X^b)).coeff x

noncomputable def sweep (R : Index q → Op) : P q →ₗ[ℂ] P q :=
  chargedQPSecondRowsLinear Op.a Op.b Op.c R (List.finRange (q+1))

noncomputable def det (R : Index q → Op) (F : P q) : P q :=
  ∑ σ : Perm (Index q), character 2 σ • sweep (R ∘ σ) F

noncomputable def product (f : Index q → ℂ[X]) : P q :=
  ∏ i, chargedLiftRow i (f i)

theorem sweep_product (R : Index q → Op) (f : Index q → ℂ[X]) :
    sweep R (product f) = product (fun i => applyOp (R i) (f i)) := by
  change chargedQPSecondRowsApply _ _ _ R _ _ = _
  rw [product,chargedQPSecondRowsApply_lifts _ _ _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_toFinset,List.mem_finRange,if_true]
  rfl

theorem product_monomial (d : Index q →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c = c • product (fun i => X^(d i)) := by
  have he : chargedExponentVector (fun i => d i) = d := by ext; rfl
  simpa only [product,chargedLiftRow,eval₂_pow,eval₂_X,Algebra.smul_def,
    MvPolynomial.algebraMap_eq,he] using (chargedExponentMonomial (fun i => d i) c).symm

theorem product_coeff (f : Index q → ℂ[X]) (x : Exp q) :
    coordinates q (product f) x = ∏ i, (f i).coeff (x i) := by
  let D := (∑ i, x i) + ∑ i, (f i).natDegree
  have h (i) : (f i).natDegree ≤ D :=
    (Finset.single_le_sum (f:=fun j => (f j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  have hh (i) : x i ≤ D :=
    (Finset.single_le_sum (f:=x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  exact chargedQPProductLift_coeff f h (fun i => ⟨x i,Nat.lt_succ_of_le (hh i)⟩)

theorem sweep_coeff (R : Index q → Op) (F : P q) :
    coordinates q (sweep R F) = applyRows (matrix ∘ R) F := by
  induction F using MvPolynomial.induction_on' with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | monomial d c =>
    funext x
    rw [apply_monomial,product_monomial,map_smul,sweep_product,map_smul,Pi.smul_apply,
      smul_eq_mul,product_coeff]
    rfl

theorem det_coeff (R : Index q → Op) (F : P q) :
    coordinates q (det R F) = slater (matrix ∘ R) F := by
  simp only [det,slater,map_sum,map_smul,sweep_coeff]
  rfl

end FQHEResearch.JainK02Sweep
