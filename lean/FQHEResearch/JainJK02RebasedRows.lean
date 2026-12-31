import FQHEResearch.JainJK02FullRowRebase
import FQHEResearch.JainA02ActualSingletLink

open MvPolynomial
namespace FQHEResearch.JainJK02RebasedRows
open JainJK02PhysicalSchedule JainJK02FullRowRebase JainJK02RebaseSequence
open JainJK02RebaseBlocks JainJK02PhysicalRows JainA02ActualSingletRows
open JainA02OperatorDeterminant JainA02RelativeIdeal JainA02GlobalRaise JainOrderedParticle

variable {t : ℕ}

private theorem cancelInteriorRing {R : Type*} [CommRing R] (a b x f d : R) (j : ℕ) :
    a*(b*x^j*f+x^(j+1)*d)+(-b*a)*(x^j*f)=a*x^(j+1)*d := by ring

theorem normalizedAdjacent {N : ℕ} (M : ℂ) (hM : M+2≠0) (i : Fin (N+1)) (j : ℕ) (F : P N) :
    C ((M+2)⁻¹)*rowA i M j F+C ((M+2)⁻¹)*rowB i (j+1) F=(X i)^j*F := by
  rw [← mul_add,unshifted_adjacent_sum,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ hM,map_one,one_mul]

/-- The complete physical rebase has the exact manuscript A row
on every interior U_j. -/
theorem rebased_U (M q : ℂ) (hM : M+2≠0) (j : Fin t) (c : Row t) (F : P (2*t+1)) :
    rebase (fullRebase (M+2) q t) (physicalRow M) (U j) c F=
      (X (particleIndex c):P (2*t+1))^j.val*F := by
  rw [(fullRebase_block (M+2) q j (physicalRow M)).1]
  change blockApply (interiorBlock (M+2) q j) (physicalRow M) (interiorBlock (M+2) q j).r c F=_
  rw [blockApply_r]
  simp only [LinearMap.add_apply,LinearMap.smul_apply]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  change C ((M+2)⁻¹)*rowA (particleIndex c) M j.val F+
    C ((M+2)⁻¹)*rowB (particleIndex c) (j.val+1) F=_
  exact normalizedAdjacent M hM _ _ F

/-- The paired interior V_{j+1} loses its ordinary part and is
exactly z^(j+1) ∂/q after the complete schedule. -/
theorem rebased_Vnext (M q : ℂ) (hM : M+2≠0) (j : Fin t) (c : Row t) (F : P (2*t+1)) :
    rebase (fullRebase (M+2) q t) (physicalRow M) (Vnext j) c F=
      C q⁻¹*(X (particleIndex c):P (2*t+1))^(j.val+1)*chargedPartial (particleIndex c) F := by
  rw [(fullRebase_block (M+2) q j (physicalRow M)).2]
  change blockApply (interiorBlock (M+2) q j) (physicalRow M) (interiorBlock (M+2) q j).s c F=_
  rw [blockApply_s]
  simp only [LinearMap.add_apply,LinearMap.smul_apply]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  change C q⁻¹*rowB (particleIndex c) (j.val+1) F+
    C (-((j.val:ℂ)+1)*q⁻¹)*
      (C ((M+2)⁻¹)*rowA (particleIndex c) M j.val F+
       C ((M+2)⁻¹)*rowB (particleIndex c) (j.val+1) F)=_
  rw [normalizedAdjacent M hM,unshifted_lower_succ,map_mul,map_neg]
  exact cancelInteriorRing (C q⁻¹ : P (2*t+1)) (C ((j.val:ℂ)+1))
    (X (particleIndex c):P (2*t+1)) F (chargedPartial (particleIndex c) F) j.val

theorem rebased_Vfirst (M q : ℂ) (c : Row t) (F : P (2*t+1)) :
    rebase (fullRebase (M+2) q t) (physicalRow M) (Vfirst t) c F=
      C q⁻¹*chargedPartial (particleIndex c) F := by
  rw [fullRebase_first]
  simp only [LinearMap.smul_apply]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  change C q⁻¹*rowB (particleIndex c) 0 F=_
  rw [unshifted_first]
  rfl

/-- Literal last row retained after q-rescaling at actual flux.
n=t+1, so exponent t is n−1. -/
theorem rebased_Ulast (q : ℕ) (hq : 0<q) (c : Row t) (F : P (2*t+1)) :
    let M : ℂ := (q:ℂ)*(2*((t:ℂ)+1)-1)+((t:ℂ)+1)-2
    rebase (fullRebase (M+2) (q:ℂ) t) (physicalRow M) (Ulast t) c F=
      C (2*((t:ℂ)+1)-1)*(X (particleIndex c):P (2*t+1))^t*F-
      C ((q:ℂ)⁻¹)*(X (particleIndex c):P (2*t+1))^(t+1)*chargedPartial (particleIndex c) F := by
  dsimp only
  rw [fullRebase_last]
  simp only [LinearMap.smul_apply]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  change C ((q:ℂ)⁻¹)*rowA (particleIndex c) _ t F=_
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using
    unshifted_last (particleIndex c) (t+1) q (by omega) hq F

/-- The normalized operator determinant is the original raw
operator determinant times exactly the product of row scales. -/
theorem rebased_det (M q : ℂ) (F : P (2*t+1)) :
    operatorDet (rebase (fullRebase (M+2) q t) (physicalRow M))
      (JainActualDifferentialProjection.fullList (t+1)) F=
      (((M+2)⁻¹)^t*(q⁻¹)^(t+2)) •
        operatorDet (physicalRow M) (JainActualDifferentialProjection.fullList (t+1)) F := by
  rw [rebase_det _ _ _ (JainActualDifferentialProjection.fullList_nodup _) (fun i=>by simp [JainActualDifferentialProjection.fullList])]
  rw [fullRebase_scale]

end FQHEResearch.JainJK02RebasedRows
