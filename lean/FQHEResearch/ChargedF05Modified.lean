import FQHEResearch.ChargedF05NoLeft
import FQHEResearch.ChargedF05BBlock

/-! The cleared differential on an alternating B block is itself a
physical row determinant with collinear pair covectors. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant JainA05PairSum

variable {n : ℕ}

def modifiedMap (p : ℕ) (W N : Uni) : Uni →ₗ[ℂ] Row where
  toFun := modified p W N
  map_add' f g := by
    simp [modified,mul_add,Prod.mk_add_mk]
    ring
  map_smul' a f := by
    simp [modified,Prod.smul_mk,Polynomial.smul_eq_C_mul]
    constructor <;> ring

theorem modified_sweep (p : ℕ) (W N : Uni) (H : V (n+1)) (g : Fin (n+1) → Uni) :
    sweepRows H (modified p W N ∘ g) =
      bridge p W N H (∏ i, chargedLiftRow i (g i)) := by
  refine on_powers ((sweepRows H).compLinearMap (fun _ => modifiedMap p W N))
    ((bridge p W N H).compMultilinearMap (tensor n)) ?_ g
  intro a r
  let f (i : Fin (n+1)) : Uni := Polynomial.X^(r i).val
  change sweepRows H (modified p W N ∘ f) = bridge p W N H (tensor n f)
  rw [show tensor n f = _ from tensor_X (fun i => (r i).val),bridge_basis,sweepRows_apply]
  induction List.finRange (n+1) with
  | nil => rfl
  | cons i l ih =>
    rw [sweep,ih,chargedPowerClearedRowsApply,localRow_apply]
    simp [chargedPowerClearedRow,chargedBasisF,chargedBasisG,chargedPhysicalRowB,f,modified,
      chargedRowAt,chargedLiftRow,Polynomial.eval₂_mul]
    ring

theorem modified_det (p : ℕ) (W N : Uni) (g : Fin (n+1) → Uni) :
    bridge p W N (chargedVandermonde^p) (BBlock g) =
    localDet p (modified p W N ∘ g) := by
  rw [BBlock,Matrix.det_apply',map_sum,localDet,operatorDet]
  apply Finset.sum_congr rfl
  intro σ _
  have h : ((Perm.sign σ:ℤ) : V (n+1)) = C ((Perm.sign σ:ℤ):ℂ) := by simp
  rw [h,← smul_eq_C_mul,map_smul]
  exact congrArg (fun z => ((Perm.sign σ:ℤ):ℂ) • z)
    (modified_sweep p W N (chargedVandermonde^p) (g ∘ σ)).symm

end FQHEResearch.OrbitalWindow.Mark
