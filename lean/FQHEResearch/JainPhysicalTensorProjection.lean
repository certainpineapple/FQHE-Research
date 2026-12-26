import FQHEResearch.JainSpherePhysicalRows
import FQHEResearch.JainActualProjectedExtrema
import FQHEResearch.JainUnshiftedProjected

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainPhysicalTensorProjection
open FQHEResearch.JainSpherePhysicalRows
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainElectronicGlobalChain

def physicalFlux (n q : ℕ) : ℕ := q*(2*n-1)+n-2

theorem flux_cast (n q : ℕ) (hn : 2≤n) :
    (physicalFlux n q : ℝ)=physicalM n q := by
  unfold physicalFlux physicalM
  rw [Nat.cast_sub (by omega : 2≤q*(2*n-1)+n),Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (by omega : 1≤2*n)]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

/-- Explicit finite tensor-product projection coefficient: sum all
signed native Vandermonde and filled-shell Slater monomial terms;
each tensor factor coefficient is the actual one-particle sphere
orthogonal projection coefficient. -/
noncomputable def tensorCoeff (n q : ℕ) (m : Fin n × Bool → Fin (physicalFlux n q+1)) : ℂ :=
  ∑ π : Fin q → Equiv.Perm (Fin n × Bool),
    ∑ σ : Equiv.Perm (Fin n × Bool),
      (vandermondeSign π : ℂ)*((sign σ : ℤ) : ℂ)*
        ∏ i,basisProjectionCoeff (physicalFlux n q)
          (inputExponent π i+(σ i).1.val) (σ i).2 (m i)

theorem input_degree_bound (n q : ℕ) (hn : 2≤n)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (i : Fin n × Bool) :
    inputExponent π i+(σ i).1.val≤physicalFlux n q+1 := by
  have ha := inputExponent_max π i
  have hj := (σ i).1.isLt
  unfold physicalFlux
  omega

/-- Actual per-particle projected basis factor matches the Eq9
row weight if and only if the actual output exponent matches;
otherwise it is exactly zero. -/
theorem physical_basis_factor (n q : ℕ) (hn : 2≤n)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → Fin (physicalFlux n q+1)) (i : Fin n × Bool) :
    (((physicalFlux n q : ℝ)+2 : ℝ) : ℂ)*
      basisProjectionCoeff (physicalFlux n q) (inputExponent π i+(σ i).1.val)
        (σ i).2 (m i) =
      if shiftedOutput π σ i=(m i).val+1 then
        (physicalWeight (physicalM n q) (fun c => (inputExponent π c : ℝ)) (σ i) i : ℂ)
      else 0 := by
  rw [actual_row_all_basis _ _ (input_degree_bound n q hn π σ i)]
  rw [← flux_cast n q hn]
  rcases he : σ i with ⟨j,b⟩
  cases b
  · have hf : shiftedOutput π σ i=(m i).val+1 ↔ (m i).val+1=inputExponent π i+j.val := by
      simp [shiftedOutput,rowLabel,he,eq_comm]
    simp only [hf]
    simp [he,physicalWeight,Matrix.of_apply,Nat.cast_add] <;> split_ifs <;> push_cast <;> ring
  · have hf : shiftedOutput π σ i=(m i).val+1 ↔ (m i).val=inputExponent π i+j.val := by
      simp [shiftedOutput,rowLabel,he] <;> omega
    simp only [hf]
    simp [he,physicalWeight,Matrix.of_apply,Nat.cast_add] <;> split_ifs <;> push_cast <;> ring

/-- Exact physical tensor coefficient = ordinary projected
multivariate polynomial coefficient, scaled by common factor
(M_q+2)^(2n). All unphysical rows and mismatching basis
coefficients vanish term by term. -/
theorem actual_tensor_coefficient (n q : ℕ) (hn : 2≤n)
    (m : Fin n × Bool → Fin (physicalFlux n q+1)) :
    ((((physicalFlux n q : ℝ)+2 : ℝ) : ℂ)^(2*n))*tensorCoeff n q m =
      ((MvPolynomial.coeff (exponentVector (fun i=>(m i).val))
        (unshiftedProjectedPolynomial n q (physicalM n q)) : ℝ) : ℂ) := by
  classical
  rw [← coeff_shifted_unshifted n q (physicalM n q) (fun i => (m i).val),shiftedProjected_coeff]
  unfold tensorCoeff
  simp only [Finset.mul_sum]
  change _ = Complex.ofRealHom _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro σ _
  let C : ℂ := (((physicalFlux n q : ℝ)+2 : ℝ) : ℂ)
  let f : Fin n × Bool → ℂ := fun i =>
    basisProjectionCoeff (physicalFlux n q) (inputExponent π i+(σ i).1.val) (σ i).2 (m i)
  have hC : C^(2*n)=∏ _i : Fin n × Bool,C := by simp [Nat.mul_comm]
  have he : C^(2*n)*((vandermondeSign π : ℂ)*((sign σ : ℤ) : ℂ)*(∏ i,f i))=
      (vandermondeSign π : ℂ)*((sign σ : ℤ) : ℂ)*(∏ i,C*f i) := by
    rw [hC,Finset.prod_mul_distrib]
    ring
  change C^(2*n)*((vandermondeSign π : ℂ)*((sign σ : ℤ) : ℂ)*(∏ i,f i))=_
  rw [he]
  simp_rw [show ∀ i,C*f i=if shiftedOutput π σ i=(m i).val+1 then
    (physicalWeight (physicalM n q) (fun c => (inputExponent π c : ℝ)) (σ i) i : ℂ) else 0
    from physical_basis_factor n q hn π σ m]
  by_cases h : ∀ i,shiftedOutput π σ i=(m i).val+1
  · rw [if_pos h]
    simp only [h,if_pos,Units.smul_def,zsmul_eq_mul]
    rw [map_mul,map_mul,map_prod]
    have hhom : ∀ r:ℝ, Complex.ofRealHom r=(r:ℂ) := fun _=>rfl
    simp only [hhom,Complex.ofReal_intCast] <;> ring
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : (∏ j,if shiftedOutput π σ j=(m j).val+1 then
        (physicalWeight (physicalM n q) (fun c => (inputExponent π c : ℝ)) (σ j) j : ℂ) else 0)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hz,if_neg h,mul_zero,map_zero]

end FQHEResearch.JainPhysicalTensorProjection
