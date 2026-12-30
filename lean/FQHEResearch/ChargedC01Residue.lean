import FQHEResearch.ChargedC01Rows
import FQHEResearch.ChargedWFreshContraction

/-! Evaluation of the derivative coefficient at a clearing root kills
every row except its own special row. -/

open Polynomial Finset
namespace FQHEResearch.ChargedC01
open JainA05LocalRows JainA05RowProducts
noncomputable section

variable {r : ℕ} {S : Finset ℂ} {t : Args r}

def residue (z : ℂ) : Row →ₗ[ℂ] ℂ where
  toFun d := d.2.eval z
  map_add' d e := by simp
  map_smul' c d := by simp [smul_eq_C_mul]

def residueFactor (p : ℕ) (S : Finset ℂ) (t u : Args r) (i : Fin r) :=
  (chargedCenterProduct (omitPoint S t (some i))).eval (t i) *
    (insertions p t u (some i)).eval (t i)

theorem residue_away (p : ℕ) (u : Args r) {z : ℂ} {m : Option (Fin r)}
    (h : z ∈ omitPoint S t m) (d : Row) : residue z (cleared p S t u m d) = 0 := by
  change ((chargedCenterProduct (omitPoint S t m)) * _).eval z = 0
  rw [eval_mul,chargedCenterProduct_eval_eq_zero _ _ h,zero_mul]

theorem residue_mark (p : ℕ) (S : Finset ℂ) (t u : Args r) (i : Fin r) (d : Row) :
    residue (t i) (cleared p S t u (some i) d) = u i * residueFactor p S t u i := by
  change ((chargedCenterProduct (omitPoint S t (some i))) *
    ((plain d (some i) u).2 * insertions p t u (some i))).eval (t i) = _
  simp [plain,smul_eq_C_mul,residueFactor]
  ring

theorem residue_nonzero (p : ℕ) (S : Finset ℂ) (ht : Function.Injective t) (i : Fin r) :
    residueFactor p S t 0 i ≠ 0 := by
  classical
  apply mul_ne_zero
  · exact chargedCenterProduct_eval_ne_zero_off _ _ (not_mem_erase _ _)
  rw [insertions,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using sub_ne_zero.mpr (ht.ne hij)

theorem regular_insertions (p : ℕ) (t : Args r) (m : Option (Fin r)) :
    Family (fun u => insertions p t u m) := by
  apply fam_prod univ (fun j u => if m = some j then 1 else X - C (t j - p*u j))
  intro j _
  by_cases h : m = some j
  · simp only [if_pos h]; exact fam_const _
  simp only [if_neg h]
  have he (u : Args r) : X - C (t j - p*u j) = X + (0 - (t j - p*u j)) • (1 : ℂ[X]) := by
    rw [smul_eq_C_mul,mul_one,zero_sub,map_neg,sub_eq_add_neg]
  simp only [he]
  exact (fam_const _).add (Family.term ((reg_const 0).sub
    ((reg_const _).sub ((reg_const _).mul (reg_arg j)))) _)

theorem regular_residue (p : ℕ) (S : Finset ℂ) (t : Args r) (i : Fin r) :
    Regular (fun u => residueFactor p S t u i) :=
  (reg_const _).mul ((regular_insertions p t (some i)).regular (show ℂ[X] →ₗ[ℂ] ℂ from
    { toFun := fun a => a.eval (t i)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp [smul_eq_C_mul] }))

end
end FQHEResearch.ChargedC01
