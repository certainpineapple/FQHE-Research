import FQHEResearch.JainActualPartial
import FQHEResearch.JainAllRowSweep
import FQHEResearch.JainVandermondeExpansion

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainActualDifferentialProjection
open FQHEResearch.JainActualPartial
open FQHEResearch.JainAllRowSweep
open FQHEResearch.JainVandermondeExpansion
open FQHEResearch.JainRowMonomialAction
open FQHEResearch.JainRowDerivativeLoss
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor

abbrev Part (n : ℕ) := Fin n × Bool

noncomputable def fullList (n : ℕ) : List (Part n) := Finset.univ.toList

theorem fullList_nodup (n : ℕ) : (fullList n).Nodup := Finset.nodup_toList _

def physicalRowData {n : ℕ} (σ : Equiv.Perm (Part n)) (i : Part n) : ℕ×Bool :=
  ((σ i).1.val,(σ i).2)

theorem full_output {n q : ℕ} (π : Fin q → Equiv.Perm (Part n))
    (σ : Equiv.Perm (Part n)) :
    outputExponents (physicalRowData σ) (fullList n) (inputExponent π)=
      shiftedOutput π σ := by
  funext i
  simp [outputExponents,fullList,physicalRowData,rowPower,rowLabel,shiftedOutput]
  cases h : (σ i).2 <;> simp [h]

theorem full_weight {n q : ℕ} (M : ℝ) (π : Fin q → Equiv.Perm (Part n))
    (σ : Equiv.Perm (Part n)) :
    sweepWeight (M : ℂ) (physicalRowData σ) (fullList n) (inputExponent π)=
      ((∏ i,physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i) : ℂ) := by
  classical
  unfold sweepWeight
  rw [← List.prod_toFinset _ (fullList_nodup n)]
  simp only [fullList,Finset.toList_toFinset]
  apply Finset.prod_congr rfl
  intro i _
  rcases h : σ i with ⟨j,b⟩
  cases b <;> simp [rowScalar,physicalRowData,physicalWeight,h,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_natCast] <;> ring

theorem copySign_complex {n q : ℕ} (π : Fin q → Equiv.Perm (Part n)) :
    (copySign π : ℂ)=(vandermondeSign π : ℂ) := by
  unfold copySign vandermondeSign
  change (∏ f, ((sign (π f):ℤ):ℂ)) = Complex.ofRealHom (∏ f, ((sign (π f):ℤ):ℝ))
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro f _
  simp

/-- Actual differential operator definition of the projected
Slater determinant, in shifted chart, over ℂ using the actual B01
partial derivative. The n=t+1 rows cover every particle once. -/
noncomputable def differentialProjection (t q : ℕ) (M : ℝ) :
    CPoly (t+1) :=
  ∑ σ : Equiv.Perm (Part (t+1)),MvPolynomial.C ((sign σ : ℤ) : ℂ)*
    rowSweep (partialAt t) (M : ℂ) (physicalRowData σ) (fullList (t+1))
      ((orderedVanderR (R:=ℂ) (t+1))^q)

/-- EXACT identification with the already accepted literal full
monomial polynomial. Every Vandermonde permutation and every
Slater row term is included; row operator composition is actual
and not an assumed representation. -/
theorem differentialProjection_eq (t q : ℕ) (M : ℝ) :
    differentialProjection t q M=
      MvPolynomial.map Complex.ofRealHom (shiftedProjectedPolynomial (t+1) q M) := by
  classical
  unfold differentialProjection shiftedProjectedPolynomial
  rw [orderedVander_power_expansion]
  simp_rw [rowSweep_sum (partialAt t) (partial_laws t)]
  simp only [Finset.mul_sum,map_sum,MvPolynomial.map_monomial]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro σ _
  rw [rowSweep_productTerm (partialAt t) (partial_laws t) _ _ _
    (fullList_nodup (t+1)),full_output,full_weight,productTerm_monomial,
    MvPolynomial.C_mul_monomial,copySign_complex]
  congr 1
  simp only [Units.smul_def,zsmul_eq_mul]
  let g : Part (t+1)→ℝ := fun i=>physicalWeight M (fun c=>(inputExponent π c:ℝ)) (σ i) i
  change (((sign σ:ℤ):ℂ) * ((∏ i,(g i:ℂ)) * (vandermondeSign π:ℂ))) = Complex.ofRealHom (vandermondeSign π * (((sign σ:ℤ):ℝ) * (∏ i,g i)))
  rw [map_mul,map_mul,map_prod]
  have hhom : ∀ r:ℝ, Complex.ofRealHom r=(r:ℂ) := fun _=>rfl
  simp only [hhom,Complex.ofReal_intCast] <;> ring

end FQHEResearch.JainActualDifferentialProjection
