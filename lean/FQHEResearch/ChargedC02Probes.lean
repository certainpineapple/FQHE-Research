import FQHEResearch.ChargedC02Coordinates
import FQHEResearch.ChargedC02Chain

/-! Fixed highest-row covectors in (B.51). These are evaluated on
the cleared rows, so no poles are present in the determinant. -/

open Polynomial
namespace FQHEResearch.ChargedC02
open JainA05LocalRows JainA05RankStability.Exterior
noncomputable section

variable {a k : ℕ} {κ c : ℂ}

def valueB (x : ℂ) : Probe where
  toFun R := R.2.eval x
  map_add' _ _ := eval_add
  map_smul' z R := by simp [Algebra.smul_def]

def jetB (x : ℂ) : Probe where
  toFun R := R.2.derivative.eval x
  map_add' R S := by simp
  map_smul' z R := by simp [Algebra.smul_def]

def valueF (κ c x : ℂ) : Probe where
  toFun R := κ⁻¹ * (R.1.eval x+c*R.2.derivative.eval x)
  map_add' R S := by simp; ring
  map_smul' z R := by simp [Algebra.smul_def]; ring

theorem valueF_basis (hκ : κ ≠ 0) (x : ℂ) (b : Label a) :
    valueF κ c x (powerBasis κ c b) = chargedEvalCovector 0 x b := by
  change κ⁻¹ * ((chargedPowerBasisA κ c b).eval x +
    c * (chargedPowerBasisB b).derivative.eval x) = _
  rw [chargedPowerBasis_Aplus_cBprime,inv_mul_cancel_left₀ hκ]

def centres (κ c : ℂ) (z : Fin k → ℂ) (i : Fin (width k)) : Probe :=
  Sum.elim (fun j => valueF κ c (z j)) (fun j => valueB (z j)) (chargedB02AllColumnCode k i)

theorem centres_basis (hκ : κ ≠ 0) (z : Fin k → ℂ) :
    (fun (i : Fin (width k)) (b : Label a) => centres κ c z i (powerBasis κ c b)) =
      chargedB02AllInterleave k z := by
  funext i b
  obtain ⟨j,rfl⟩ := (chargedB02AllColumnEquiv k).symm.surjective i
  change centres κ c z (chargedB02AllColumnDecode k j) (powerBasis κ c b) =
    chargedB02AllInterleave k z (chargedB02AllColumnDecode k j) b
  rw [centres,chargedB02AllColumnCodeDecode]
  cases j with
  | inl j => rw [chargedB02AllColumn_left]; exact valueF_basis hκ _ _
  | inr j => rw [chargedB02AllColumn_right]; rfl

def read (κ c : ℂ) (z : Fin k → ℂ) (f g : Probe) :
    chargedAlternatingTensorSpace a (width k+2) →ₗ[ℂ] ℂ where
  toFun T := test (Fin.cons f (Fin.cons g (centres κ c z))) κ c T.val
  map_add' T U := by
    simp only [test,chargedB02CovectorEval_explicit,Submodule.coe_add,Pi.add_apply,
      add_mul,Finset.sum_add_distrib]
  map_smul' r T := by
    simp only [test,chargedB02CovectorEval_explicit,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem read_chain (hκ : κ ≠ 0) (z : Fin k → ℂ) (f g : Probe)
    (T : chargedAlternatingTensorSpace a (width k+2)) :
    read κ c z f g T = chargedB02AllPairChain k z
      (two (fun b => f (powerBasis κ c b)) (fun b => g (powerBasis κ c b)) T.val) := by
  rw [chargedB02AllPairChain_covector_eval k z _ (two_alt _ _ T.prop)]
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk,test]
  rw [chargedB02CovectorEval_head]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [chargedB02CovectorEval_head]
  simp only [Fin.cons_zero,Fin.cons_succ,centres_basis hκ]
  rfl

end
end FQHEResearch.ChargedC02
