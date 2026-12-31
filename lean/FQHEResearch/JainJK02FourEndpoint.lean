import FQHEResearch.JainJK02FourInterpolation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators
namespace FQHEResearch.JainJK02FourEndpoint
open Matrix Polynomial JainJK02MatchingDeterminant JainJK02MatchingSets
open JainJK02MatchingExponent JainJK02VandermondeRead JainJK02CanonicalMatchings
open JainJK02LiteralColumns JainJK02FourInterpolation JainJK02FourSample
open JainA02ActualSingletRows JainA02PhysicalDelta JainA02Eq14Factors
open JainA02RelativeIdeal JainOrderedParticle JainA02FourBoundary

theorem matching_empty_only (z : Fin 4→ℂ) :
    matchingSum (t:=1) 0 z=(matchingMatrix (t:=1) z ∅).det := by
  classical
  unfold matchingSum
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  · simp [disjointEndpoints]
  · intro T hT hn
    have hc : T.card≠0 := fun h=>hn (Finset.card_eq_zero.mp h)
    by_cases h : disjointEndpoints T
    · rw [if_pos h,zero_pow hc,zero_mul,zero_mul]
    · rw [if_neg h]

noncomputable def z4 (i : Fin 4) : ℂ := i.val

theorem z4_injective : Function.Injective z4 := by
  intro a b h
  apply Fin.ext
  change (a.val:ℂ)=(b.val:ℂ) at h
  exact_mod_cast h

theorem field4 (i : Fin 4) : fieldS z4 i=(![(-11/6:ℂ),-1/2,1/2,11/6] : Fin 4→ℂ) i := by
  have hs : fieldS z4 i=∑ j:Fin 4,(z4 i-z4 j)⁻¹ := by
    unfold fieldS
    have he:=Finset.sum_erase_add (s:=(Finset.univ : Finset (Fin 4)))
      (f:=fun j=>(z4 i-z4 j)⁻¹) (Finset.mem_univ i)
    simpa only [sub_self,_root_.inv_zero,add_zero] using he
  rw [hs]
  fin_cases i <;> norm_num [z4,Fin.sum_univ_succ]

noncomputable def numericMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (![![-11/6,-1/2,1/2,11/6],![1,1,1,1],![0,-1/2,1,11/2],![0,7/2,4,-15/2]] :
    Fin 4→Fin 4→ℂ) i j

theorem matchingMatrix_z4 :
    (matchingMatrix (t:=1) z4 ∅).submatrix (particleEquiv 2).symm (particleEquiv 2).symm=
      numericMatrix := by
  ext i j
  change matchingMatrix (t:=1) z4 ∅ (particleAt (n:=2) i) (particleAt (n:=2) j)=_
  simp only [matchingMatrix,particleIndex_at,endpointExp,Finset.sum_empty,Finsupp.zero_apply,
    Nat.zero_ne_one,if_false,field4]
  fin_cases i <;> fin_cases j <;>
    norm_num [ordinaryCol,rawDerivativeCol,particleAt,numericMatrix,z4,Fin.last]

theorem numericMatrix_det : numericMatrix.det=(70/3:ℂ) := by
  have h0 : (numericMatrix.submatrix Fin.succ (0:Fin 4).succAbove).det=(-39/2:ℂ) := by
    rw [Matrix.det_fin_three]
    change (1:ℂ)*(1:ℂ)*(-15/2:ℂ)-(1:ℂ)*(11/2:ℂ)*(4:ℂ)-(1:ℂ)*(-1/2:ℂ)*(-15/2:ℂ)+(1:ℂ)*(11/2:ℂ)*(7/2:ℂ)+(1:ℂ)*(-1/2:ℂ)*(4:ℂ)-(1:ℂ)*(1:ℂ)*(7/2:ℂ)=_
    norm_num
  have h1 : (numericMatrix.submatrix Fin.succ (1:Fin 4).succAbove).det=(-59/2:ℂ) := by
    rw [Matrix.det_fin_three]
    change (1:ℂ)*(1:ℂ)*(-15/2:ℂ)-(1:ℂ)*(11/2:ℂ)*(4:ℂ)-(1:ℂ)*(0:ℂ)*(-15/2:ℂ)+(1:ℂ)*(11/2:ℂ)*(0:ℂ)+(1:ℂ)*(0:ℂ)*(4:ℂ)-(1:ℂ)*(1:ℂ)*(0:ℂ)=_
    norm_num
  have h2 : (numericMatrix.submatrix Fin.succ (2:Fin 4).succAbove).det=(-31/2:ℂ) := by
    rw [Matrix.det_fin_three]
    change (1:ℂ)*(-1/2:ℂ)*(-15/2:ℂ)-(1:ℂ)*(11/2:ℂ)*(7/2:ℂ)-(1:ℂ)*(0:ℂ)*(-15/2:ℂ)+(1:ℂ)*(11/2:ℂ)*(0:ℂ)+(1:ℂ)*(0:ℂ)*(7/2:ℂ)-(1:ℂ)*(-1/2:ℂ)*(0:ℂ)=_
    norm_num
  have h3 : (numericMatrix.submatrix Fin.succ (3:Fin 4).succAbove).det=(-11/2:ℂ) := by
    rw [Matrix.det_fin_three]
    change (1:ℂ)*(-1/2:ℂ)*(4:ℂ)-(1:ℂ)*(1:ℂ)*(7/2:ℂ)-(1:ℂ)*(0:ℂ)*(4:ℂ)+(1:ℂ)*(1:ℂ)*(0:ℂ)+(1:ℂ)*(0:ℂ)*(7/2:ℂ)-(1:ℂ)*(-1/2:ℂ)*(0:ℂ)=_
    norm_num
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (-1:ℂ)^0*(-11/6:ℂ)*(numericMatrix.submatrix Fin.succ (0:Fin 4).succAbove).det+((-1:ℂ)^1*(-1/2:ℂ)*(numericMatrix.submatrix Fin.succ (1:Fin 4).succAbove).det+((-1:ℂ)^2*(1/2:ℂ)*(numericMatrix.submatrix Fin.succ (2:Fin 4).succAbove).det+((-1:ℂ)^3*(11/6:ℂ)*(numericMatrix.submatrix Fin.succ (3:Fin 4).succAbove).det+(0))))=_
  rw [h0,h1,h2,h3]
  norm_num

theorem four_endpoint_nonzero (p : ℕ) :
    (MvPolynomial.eval z4 (Delta 3))^p*matchingSum (t:=1) 0 z4≠0 := by
  have hD : MvPolynomial.eval z4 (Delta 3)≠0 := by
    rw [deltaValue_product]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    have hne : e.val.1≠e.val.2 := fun h=>(ne_of_lt e.prop) (congrArg Fin.val h)
    exact sub_ne_zero.mpr (z4_injective.ne hne.symm)
  rw [matching_empty_only,← Matrix.det_submatrix_equiv_self (particleEquiv 2).symm (matchingMatrix (t:=1) z4 ∅),
    matchingMatrix_z4,numericMatrix_det]
  exact mul_ne_zero (pow_ne_zero _ hD) (by norm_num)

/-- Literal HC/empty-matching endpoint is a nonzero physical
four-electron ray, not just an algebraic zero-line constraint. -/
theorem four_matching_endpoint (p : ℕ) (hp : 0<p) :
    ∃ c : ℂ,c≠0 ∧ ∀ z : Fin 4→ℂ,Function.Injective z→
      (MvPolynomial.eval z (Delta 3))^p*matchingSum (t:=1) 0 z=
        c*MvPolynomial.eval z (nativeFour p) := by
  obtain ⟨c,hc⟩:=four_matching_line p hp 3
  have he (z : Fin 4→ℂ) (hz : Function.Injective z) :
      (MvPolynomial.eval z (Delta 3))^p*matchingSum (t:=1) 0 z=
        c*MvPolynomial.eval z (nativeFour p) := by simpa using hc z hz
  refine ⟨c,?_,he⟩
  intro h
  exact four_endpoint_nonzero p (by rw [he z4 z4_injective,h,zero_mul])

end FQHEResearch.JainJK02FourEndpoint
