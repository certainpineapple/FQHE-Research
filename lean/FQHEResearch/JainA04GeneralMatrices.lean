import FQHEResearch.JainA04GeneralTransfer
import FQHEResearch.JainA04PhysicalWrapper

open Matrix
open scoped BigOperators
namespace FQHEResearch.JainA04GeneralMatrices
open JainA04GeneralTransfer JainA04LiteralMatrices JainA04PhysicalWrapper
open JainAnyTargetActual JainA04Original JainA04ActualTarget
open JainTargetTransportActual JainTargetTransferModel JainMixedWeightModel
open JainElectronicNativeRows JainElectronicGlobalChain JainElectronicChoiceChain
open JainElectronicNativeNormalization JainElectronicNativeTransfer
open JainActualVandermondeDivisibility JainUnshiftedProjected JainOrderedParticle
open JainProjectedCoefficient JainPrefixLeading JainLocalTransfer

noncomputable def MSP (p x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-p-3-x,x;-x,x-2]

theorem MSP_update (p x : ℝ) : MSP p x=MS x+(2-p)•MR := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MSP,MS,MR] <;> ring

theorem MDP_independent (p x : ℝ) : MSP p x+(p+1)•MR=MS x+(3:ℝ)•MR := by
  rw [MSP_update,add_assoc,← add_smul]
  congr 1
  ring

noncomputable def letterMatrixP (p x : ℝ) (s : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if s then MSP p x else MR

/-- Literal matrix multiplication by original MR and MS entries. -/
theorem rsStep_matrixP (p x : ℝ) (s : Bool) (z : ℝ×ℝ) :
    rowVector (rsRowStepP p x s z)=Matrix.vecMul (rowVector z) (letterMatrixP p x s) := by
  funext i
  cases s <;> fin_cases i <;>
    simp [rowVector,rsRowStepP,letterMatrixP,MR,MSP,Matrix.vecMul,Matrix.dotProduct,Fin.sum_univ_two] <;> ring

/-- Actual ordered product of the paper's two explicit matrices. -/
noncomputable def orderedMatrixProductP (p x : ℝ) :
    (n : ℕ) → (Fin n→Bool) → Matrix (Fin 2) (Fin 2) ℝ
  | 0,_ => 1
  | n+1,s => letterMatrixP p x (s 0)*orderedMatrixProductP p x n (fun i=>s i.succ)

theorem targetRowProduct_matrixP (p x : ℝ) (n : ℕ) (s : Fin n→Bool) (z : ℝ×ℝ) :
    rowVector (targetRowProductP p x n s z)=Matrix.vecMul (rowVector z) (orderedMatrixProductP p x n s) := by
  induction n generalizing z with
  | zero => simp [targetRowProductP,orderedMatrixProductP]
  | succ n ih =>
    rw [targetRowProductP,orderedMatrixProductP,ih,rsStep_matrixP]
    funext i
    change (∑ j : Fin 2, (∑ a : Fin 2,rowVector z a * letterMatrixP p x (s 0) a j) * orderedMatrixProductP p x n (fun u=>s u.succ) j i) =
      ∑ a : Fin 2,rowVector z a * (∑ j : Fin 2,letterMatrixP p x (s 0) a j * orderedMatrixProductP p x n (fun u=>s u.succ) j i)
    simp only [Fin.sum_univ_two] <;> ring

/-- Exact scalar X^{-2}u M_{ω1}...M_{ωb} v, in literal
Mathlib two-dimensional matrices and vectors, as printed in A04. -/
theorem targetScalar_literalP (p x : ℝ) (n : ℕ) (s : Fin n→Bool) :
    ((targetRowProductP p x n s (x,2-x)).1*x+
      (targetRowProductP p x n s (x,2-x)).2*(x-2))/x^2 =
        Matrix.dotProduct (Matrix.vecMul (rowVector (x,2-x)) (orderedMatrixProductP p x n s))
          (endpointColumn x)/x^2 := by
  rw [← targetRowProduct_matrixP]
  simp [rowVector,endpointColumn,Matrix.dotProduct,Fin.sum_univ_two]


theorem targetRows_scaleP (p x c : ℝ) (n : ℕ) (s : Fin n→Bool) (z : ℝ×ℝ) :
    targetRowProductP p x n s (scaleRow c z)=scaleRow c (targetRowProductP p x n s z) := by
  have hstep (b : Bool) (w : ℝ×ℝ) :
      rsRowStepP p x b (scaleRow c w)=scaleRow c (rsRowStepP p x b w) := by
    cases b <;> apply Prod.ext <;> simp [rsRowStepP,scaleRow] <;> ring
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [targetRowProductP,hstep,ih,targetRowProductP]

/-- Exact updated coefficient relative to the native ordinary root,
arbitrary independent p,q. The original p=2 transfer is reused only
for the shared endpoints and root; physical remultiplication is
the accepted arbitrary-target theorem. -/
theorem actual_general_A04_of_quotient (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0) :
    let Y := (orderedVandermonde (k+3))^(p-1)*Q0
    let root := MvPolynomial.coeff
      (exponentVector (physicalExponentP p (fun _ : Fin (k+3)=>false))) Y
    root≠0 ∧
    ∀ w : Fin (k+1)→Bool,
      MvPolynomial.coeff (exponentVector (physicalExponentP p (extendWord w))) Y/root =
      Matrix.dotProduct
        (Matrix.vecMul (rowVector (parameter (q:ℝ),2-parameter (q:ℝ)))
          (orderedMatrixProductP (p:ℝ) (parameter (q:ℝ)) (k+1) w))
        (endpointColumn (parameter (q:ℝ))) / (parameter (q:ℝ))^2 := by
  dsimp only
  refine ⟨actual_any_target_root_ne k p q hp hq Q0 hQ0,?_⟩
  intro w
  rw [actual_mixed_of_quotient k p q hp hq Q0 hQ0 _ (extend_valid w),
    targetModel_eqP (k+1) p q hp hq,target_full_chain_rowsP (k+1) p q hq,
    extend_internal,actual_any_target_root k p q hp hq Q0 hQ0]
  have hl : leftRow q=scaleRow (-(q:ℝ)) (unitLeft q) := rfl
  rw [hl,targetRows_scaleP]
  unfold scaleRow
  simp only [unitLeft]
  rw [← targetScalar_literalP]
  have hc := native_common_ne (k+1) q hq
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hx : parameter (q:ℝ)≠0 := by unfold parameter; positivity
  field_simp [hc,hq0,hx] <;> ring

/-- Actual sphere physical projection polynomial and arbitrary
p,q common remultiplication, each root normalized R/S coefficient. -/
theorem actual_physical_general_A04 (k p q : ℕ) (hp : 0<p) (hq : 0<q) :
    ∃ Q : Poly (k+3),
      sphereProjected (k+3) q=(orderedVandermonde (k+3))^(q-1)*Q ∧
      let Y := (orderedVandermonde (k+3))^(p-1)*Q
      let root := MvPolynomial.coeff
        (exponentVector (physicalExponentP p (fun _ : Fin (k+3)=>false))) Y
      root≠0 ∧
      ∀ w : Fin (k+1)→Bool,
        MvPolynomial.coeff (exponentVector (physicalExponentP p (extendWord w))) Y/root =
        Matrix.dotProduct
          (Matrix.vecMul (rowVector (parameter (q:ℝ),2-parameter (q:ℝ)))
            (orderedMatrixProductP (p:ℝ) (parameter (q:ℝ)) (k+1) w))
          (endpointColumn (parameter (q:ℝ))) / (parameter (q:ℝ))^2 := by
  obtain ⟨Q0,hQ0⟩:=actual_unshifted_vandermonde_dvd (k+2) q (physicalM (k+3) q)
  have h:=actual_general_A04_of_quotient k p q hp hq Q0 hQ0
  let c : ℝ := (sphereScale (k+3) q)⁻¹
  have hc : c≠0 := inv_ne_zero (sphereScale_ne _ _)
  let Q : Poly (k+3) := MvPolynomial.C c*Q0
  refine ⟨Q,?_,?_⟩
  · unfold sphereProjected Q c
    rw [hQ0]
    ring
  · dsimp only at h ⊢
    have hy : (orderedVandermonde (k+3))^(p-1)*Q=
        MvPolynomial.C c*((orderedVandermonde (k+3))^(p-1)*Q0) := by
      unfold Q
      ring
    rw [hy]
    simp only [MvPolynomial.coeff_C_mul]
    refine ⟨mul_ne_zero hc h.1,?_⟩
    intro w
    convert h.2 w using 1 <;> field_simp [hc,h.1] <;> ring

end FQHEResearch.JainA04GeneralMatrices
