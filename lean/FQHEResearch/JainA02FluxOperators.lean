import FQHEResearch.JainA02FluxLadderLink
import FQHEResearch.JainA02PhysicalSU2

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxLadderLink

set_option maxHeartbeats 400000 in
noncomputable def vectorLinear {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) : P N→ₗ[ℂ]P N where
  toFun := vectorField S a
  map_add' := vector_add S a
  map_smul' := by
    intro r f
    simp only [RingHom.id_apply,Algebra.smul_def]
    change vectorField S a (MvPolynomial.C r*f)=MvPolynomial.C r*vectorField S a f
    exact vector_C_mul S a r f

noncomputable def raiseLinear {N : ℕ} (S : Finset (Fin (N+1))) : P N→ₗ[ℂ]P N :=
  vectorLinear S 0

noncomputable def lowerLinear {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) : P N→ₗ[ℂ]P N where
  toFun := clusterLower M S
  map_add' := by intro f g; unfold clusterLower; rw [vector_add,mul_add]; ring
  map_smul' := by
    intro r f
    unfold clusterLower
    simp only [RingHom.id_apply,Algebra.smul_def]
    change (MvPolynomial.C (M:ℂ)*(∑ i∈S,MvPolynomial.X i))*(MvPolynomial.C r*f)-vectorField S 2 (MvPolynomial.C r*f)=
      MvPolynomial.C r*((MvPolynomial.C (M:ℂ)*(∑ i∈S,MvPolynomial.X i))*f-vectorField S 2 f)
    rw [vector_C_mul]; ring

noncomputable def zLinear {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) : P N→ₗ[ℂ]P N where
  toFun := clusterTwiceZ M S
  map_add' := by intro f g; unfold clusterTwiceZ; rw [vector_add,mul_add]; ring
  map_smul' := by
    intro r f
    unfold clusterTwiceZ
    simp only [RingHom.id_apply,Algebra.smul_def]
    change MvPolynomial.C ((S.card*M:ℕ):ℂ)*(MvPolynomial.C r*f)-MvPolynomial.C 2*vectorField S 1 (MvPolynomial.C r*f)=
      MvPolynomial.C r*(MvPolynomial.C ((S.card*M:ℕ):ℂ)*f-MvPolynomial.C 2*vectorField S 1 f)
    rw [vector_C_mul]; ring

theorem flux_reconstruct {N M : ℕ} (f : FluxSpace N M) :
    f.val=∑ a : Config N M,(coeffVector f a)•configMonomial a := by
  have he : vectorPoly (coeffVector f)=f := coeffVector_injective (coeff_vectorPoly _)
  have hh := congrArg Subtype.val he.symm
  simp only [vectorPoly,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Submodule.coe_smul_of_tower] at hh
  exact hh

theorem raise_basis_mem {N M : ℕ} (S : Finset (Fin (N+1))) (a : Config N M) :
    raiseLinear S (configMonomial a)∈FluxSpace N M := by
  change vectorField S 0 (configMonomial a)∈FluxSpace N M
  simp only [vectorField,pow_zero,one_mul]
  exact Submodule.sum_mem _ (fun i hi=>local_raise_mem_flux i a)

theorem lower_basis_mem {N M : ℕ} (S : Finset (Fin (N+1))) (a : Config N M) :
    lowerLinear M S (configMonomial a)∈FluxSpace N M := by
  change clusterLower M S (configMonomial a)∈_
  unfold clusterLower vectorField
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun i hi=>local_lower_mem_flux i a)

theorem linear_flux_stable {N M : ℕ} (A : P N→ₗ[ℂ]P N)
    (h : ∀ a : Config N M,A (configMonomial a)∈FluxSpace N M)
    (f : FluxSpace N M) : A f.val∈FluxSpace N M := by
  rw [flux_reconstruct,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h i)

/-- Actual flux-restricted ladder maps on the finite Hilbert
polynomial space, not formal coefficient-array models. -/
noncomputable def raiseFlux {N M : ℕ} (S : Finset (Fin (N+1))) : FluxSpace N M→ₗ[ℂ]FluxSpace N M :=
  ((raiseLinear S).comp (FluxSpace N M).subtype).codRestrict _ (linear_flux_stable _ (raise_basis_mem S))

noncomputable def lowerFlux {N M : ℕ} (S : Finset (Fin (N+1))) : FluxSpace N M→ₗ[ℂ]FluxSpace N M :=
  ((lowerLinear M S).comp (FluxSpace N M).subtype).codRestrict _ (linear_flux_stable _ (lower_basis_mem S))

/-- Actual action on arbitrary coefficient vector is matrix
multiplication of the already physical local entries. -/
theorem raiseFlux_coeff {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M) (b : Config N M) :
    coeffVector (raiseFlux S f) b=∑ a,raiseMatrix S b a*coeffVector f a := by
  change MvPolynomial.coeff (configExponent b) (raiseLinear S f.val)=_
  rw [flux_reconstruct (f:=f),map_sum]
  simp only [map_smul,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]
  congr 1
  change MvPolynomial.coeff (configExponent b) (clusterRaise S (configMonomial a))=raiseMatrix S b a
  exact actual_raise_matrix_entry S a b

theorem lowerFlux_coeff {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M) (b : Config N M) :
    coeffVector (lowerFlux S f) b=∑ a,lowerMatrix S b a*coeffVector f a := by
  change MvPolynomial.coeff (configExponent b) (lowerLinear M S f.val)=_
  rw [flux_reconstruct (f:=f),map_sum]
  simp only [map_smul,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]
  congr 1
  exact actual_lower_matrix_entry S a b

/-- The Euler z eigenvalue on every configuration monomial
is the true angular deficit weight |S|M−2∑a_i. -/
def configDeficit {N M : ℕ} (S : Finset (Fin (N+1))) (a : Config N M) : ℕ :=
  ∑ i∈S,(a i).val

noncomputable def configTwiceZ {N M : ℕ} (S : Finset (Fin (N+1))) (a : Config N M) : ℂ :=
  (S.card*M:ℕ)-2*(configDeficit S a:ℂ)

theorem z_basis_action {N M : ℕ} (S : Finset (Fin (N+1))) (a : Config N M) :
    zLinear M S (configMonomial a)=configTwiceZ S a•configMonomial a := by
  change clusterTwiceZ M S (configMonomial a)=_
  unfold clusterTwiceZ configMonomial
  rw [FQHEResearch.JainA02HighestWeightDegree.vector_euler_monomial]
  rw [Algebra.smul_def]
  change _=MvPolynomial.C (configTwiceZ S a)*_
  have hdeg : FQHEResearch.JainA02HighestWeightDegree.subsetDegree S (configExponent a)=configDeficit S a := by
    unfold FQHEResearch.JainA02HighestWeightDegree.subsetDegree configDeficit
    apply Finset.sum_congr rfl
    intro i _
    unfold configExponent
    simpa only [Finsupp.equivFunOnFinite_apply] using (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin (N+1)=>(a j).val)) i)
  rw [hdeg]
  unfold configTwiceZ configDeficit
  rw [map_sub,map_mul]
  ring

set_option maxHeartbeats 400000 in
noncomputable def zFlux {N M : ℕ} (S : Finset (Fin (N+1))) : FluxSpace N M→ₗ[ℂ]FluxSpace N M :=
  ((zLinear M S).comp (FluxSpace N M).subtype).codRestrict (FluxSpace N M)
    (fun f=>linear_flux_stable (zLinear M S) (fun a : Config N M=>by rw [z_basis_action]; exact Submodule.smul_mem (FluxSpace N M) _ (configMonomial_mem a)) f)

theorem zFlux_coeff {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M) (b : Config N M) :
    coeffVector (zFlux S f) b=configTwiceZ S b*coeffVector f b := by
  classical
  change MvPolynomial.coeff (configExponent b) (zLinear M S f.val)=_
  rw [flux_reconstruct (f:=f),map_sum]
  simp only [map_smul,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul,z_basis_action]
  unfold configMonomial
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single b]
  · simp; ring
  · intro a _ hne
    have he : configExponent a≠configExponent b:=fun h=>hne (configExponent_injective h)
    simp [he,Ne.symm he]
  · exact fun h=>False.elim (h (Finset.mem_univ _))

end FQHEResearch.JainA02FluxOperators
