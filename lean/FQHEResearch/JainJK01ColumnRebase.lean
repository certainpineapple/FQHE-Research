import FQHEResearch.JainJK01ColumnProduct

open scoped BigOperators
namespace FQHEResearch.JainJK01ColumnRebase
open MvPolynomial Matrix Equiv
open JainA02OperatorDeterminant JainJK02RebaseSequence JainJK02FullRowRebase
open JainJK02LiteralColumns JainJK02DeterminantRead JainA02ActualSingletRows
open JainA02RelativeIdeal JainOrderedParticle JainJK01Columns JainJK01ColumnProduct
open JainJK02MatchingRegular JainA02OriginalEq13 JainActualPartial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Row operations commute with evaluation of each independent
column input; this is distinct from the shared-input operator
determinant used for global projection. -/
noncomputable def evalColumns {N : ℕ} (z : Fin (N+1)→ℂ)
    (G : I→P N) (F : I→I→Op (P N)) : Matrix I I ℂ :=
  fun r c=>MvPolynomial.eval z (F r c (G c))

theorem eval_step_det {N : ℕ} (s : Step I) (z : Fin (N+1)→ℂ)
    (G : I→P N) (F : I→I→Op (P N)) :
    (evalColumns z G (stepApply s F)).det=s.scale*(evalColumns z G F).det := by
  let A:=evalColumns z G F
  have h : evalColumns z G (stepApply s F)=
      A.updateRow s.dst (s.scale • A s.dst+s.shear • A s.src) := by
    ext i j
    by_cases hi : i=s.dst
    · subst i
      simp [evalColumns,A,stepApply,Matrix.updateRow,Function.update,
        LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add]
    · simp [evalColumns,A,stepApply,Matrix.updateRow,Function.update,hi]
  rw [h,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul]
  have hdup : (A.updateRow s.dst (A s.src)).det=0 := by
    apply Matrix.det_zero_of_row_eq s.distinct
    funext j
    simp [Matrix.updateRow,s.distinct,Ne.symm s.distinct]
  have hsame : A.updateRow s.dst (A s.dst)=A := by
    ext i j
    by_cases h : i=s.dst <;> simp [Matrix.updateRow,h]
  rw [hdup,mul_zero,add_zero,hsame]

theorem eval_rebase_det {N : ℕ} (L : List (Step I)) (z : Fin (N+1)→ℂ)
    (G : I→P N) (F : I→I→Op (P N)) :
    (evalColumns z G (rebase L F)).det=scaleProduct L*(evalColumns z G F).det := by
  induction L generalizing F with
  | nil=>simp [rebase,scaleProduct]
  | cons s L ih =>
    rw [rebase,ih,eval_step_det]
    simp [scaleProduct]
    ring

variable {t : ℕ}

/-- Actual raw JK numerator: project each filled-shell orbital
after multiplying only its OWN column J_i^q. The common sphere
projection factor is (flux+2)^(-2n). -/
noncomputable def physicalJKColumns (t q : ℕ) : P (2*t+1) :=
  ((fluxM t q+2)^(2*(t+1)))⁻¹ •
    Matrix.det ((fun r c : Row t=>physicalRow (fluxM t q) r c ((columnJ (particleIndex c))^q)) :
      Matrix (Row t) (Row t) (P (2*t+1)))

theorem normalized_jk_physical_columns (z : Fin (2*t+2)→ℂ) (q : ℕ) (hq : 0<q) :
    MvPolynomial.eval z (normalizedJKDet (t:=t) q)=
      (((fluxM t q+2)/(q:ℂ))^(t+2))*MvPolynomial.eval z (physicalJKColumns t q) := by
  let G : Row t→P (2*t+1) := fun c=>(columnJ (particleIndex c))^q
  let F := physicalRow (t:=t) (fluxM t q)
  let L := fullRebase (fluxM t q+2) (q:ℂ) t
  have H := eval_rebase_det L z G F
  unfold normalizedJKDet physicalJKColumns
  rw [RingHom.map_det,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,MvPolynomial.eval_C,RingHom.map_det]
  change (evalColumns z G (rebase L F)).det=
    ((fluxM t q+2)/(q:ℂ))^(t+2)*
      (((fluxM t q+2)^(2*(t+1)))⁻¹*(evalColumns z G F).det)
  rw [H]
  dsimp [L]
  rw [fullRebase_scale]
  have hc := fluxM_add_two_ne t q hq
  have hq' : (q:ℂ)≠0 := by exact_mod_cast hq.ne'
  have hp : (fluxM t q+2)^(2*(t+1))=
      (fluxM t q+2)^t*(fluxM t q+2)^(t+2) := by rw [←pow_add]; congr 1; omega
  rw [hp,div_pow,inv_pow,inv_pow]
  field_simp
  ring

end FQHEResearch.JainJK01ColumnRebase
