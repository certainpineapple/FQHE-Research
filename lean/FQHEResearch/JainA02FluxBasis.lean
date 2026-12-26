import FQHEResearch.JainA02HighestWeightDegree
import FQHEResearch.JainA02PhysicalAdjoint
import Mathlib.Algebra.MvPolynomial.Degrees

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FluxBasis
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02PhysicalAdjoint

/-- Actual multi-particle LLL flux space: polynomial degree
at most M independently in every variable. -/
noncomputable def FluxSpace (N M : ℕ) : Submodule ℂ (P N) where
  carrier := {f | ∀ i,MvPolynomial.degreeOf i f≤M}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro f g hf hg i
    exact le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (hf i) (hg i))
  smul_mem' := by
    intro r f hf i
    rw [Algebra.smul_def]
    change MvPolynomial.degreeOf i (MvPolynomial.C r*f)≤M
    have he:=MvPolynomial.degreeOf_mul_le i (MvPolynomial.C r) f
    rw [MvPolynomial.degreeOf_C,zero_add] at he
    exact le_trans he (hf i)

noncomputable def configExponent {N M : ℕ} (a : Config N M) : Fin (N+1)→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i=>(a i).val)

theorem configExponent_injective {N M : ℕ} :
    Function.Injective (@configExponent N M) := by
  intro a b h
  funext i
  apply Fin.ext
  have he:=congrArg (fun d : Fin (N+1)→₀ℕ=>d i) h
  exact he

noncomputable def configMonomial {N M : ℕ} (a : Config N M) : P N :=
  MvPolynomial.monomial (configExponent a) 1

theorem configMonomial_mem {N M : ℕ} (a : Config N M) :
    configMonomial a∈FluxSpace N M := by
  intro i
  rw [configMonomial,MvPolynomial.degreeOf_monomial_eq]
  · change (a i).val≤M
    exact Nat.le_of_lt_succ (a i).isLt
  · norm_num

/-- Every surviving flux-bounded monomial has one actual
finite configuration, so the coefficient basis is complete. -/
theorem support_config {N M : ℕ} (f : FluxSpace N M) (d : Fin (N+1)→₀ℕ)
    (hd : MvPolynomial.coeff d f.val≠0) :
    ∃ a : Config N M,configExponent a=d := by
  let a : Config N M := fun i=>⟨d i,by
    have hi := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hd)
    have hj := f.prop i
    omega⟩
  exact ⟨a,by ext i; rfl⟩

noncomputable def coeffVector {N M : ℕ} : FluxSpace N M→ₗ[ℂ](Config N M→ℂ) where
  toFun f a:=MvPolynomial.coeff (configExponent a) f.val
  map_add' := by intro f g; funext a; simp [MvPolynomial.coeff_add]
  map_smul' := by intro r f; funext a; simp [MvPolynomial.coeff_smul]

noncomputable def vectorPoly {N M : ℕ} : (Config N M→ℂ)→ₗ[ℂ]FluxSpace N M where
  toFun v:=∑ a,v a•(⟨configMonomial a,configMonomial_mem a⟩ : FluxSpace N M)
  map_add' := by
    intro v w
    change (∑ a,(v a+w a)•(⟨configMonomial a,configMonomial_mem a⟩ : FluxSpace N M))= (∑ a,v a•(⟨configMonomial a,configMonomial_mem a⟩ : FluxSpace N M))+(∑ a,w a•(⟨configMonomial a,configMonomial_mem a⟩ : FluxSpace N M))
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r v; simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

theorem coeff_vectorPoly {N M : ℕ} (v : Config N M→ℂ) :
    coeffVector (vectorPoly v)=v := by
  classical
  funext a
  simp only [coeffVector,vectorPoly,LinearMap.coe_mk,AddHom.coe_mk]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,configMonomial,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have hn : configExponent b≠configExponent a := fun h=>hb (configExponent_injective h)
    simp [hn,Ne.symm hn]
  · exact fun h=>False.elim (h (Finset.mem_univ a))

theorem coeffVector_injective {N M : ℕ} : Function.Injective (@coeffVector N M) := by
  intro f g h
  apply Subtype.ext
  ext d
  by_cases he : ∃ a : Config N M,configExponent a=d
  · obtain ⟨a,rfl⟩ := he
    exact congrFun h a
  · have hf : MvPolynomial.coeff d f.val=0 := by by_contra hn; exact he (support_config f d hn)
    have hg : MvPolynomial.coeff d g.val=0 := by by_contra hn; exact he (support_config g d hn)
    rw [hf,hg]

noncomputable def fluxCoeffEquiv (N M : ℕ) : FluxSpace N M≃ₗ[ℂ](Config N M→ℂ) :=
  LinearEquiv.ofBijective coeffVector
    ⟨coeffVector_injective,fun v=>⟨vectorPoly v,coeff_vectorPoly v⟩⟩

/-- Literal derivative action on every actual multivariate
monomial, reusing the previously verified Euler identity and
cancelling a nonzero variable in the actual polynomial domain.
No formal derivative coefficient is assumed. -/
theorem partial_monomial {N : ℕ} (i : Fin (N+1)) (d : Fin (N+1)→₀ℕ) (r : ℂ) :
    chargedPartial i (MvPolynomial.monomial d r)=
      MvPolynomial.C (d i:ℂ)*MvPolynomial.monomial (d-Finsupp.single i 1) r := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  apply mul_left_cancel₀ (MvPolynomial.X_ne_zero i : (MvPolynomial.X i:P N)≠0)
  rw [euler_monomial]
  by_cases h : d i=0
  · simp [h]
  · have he : Finsupp.single i 1+(d-Finsupp.single i 1)=d := by
      ext j
      by_cases hj : j=i
      · subst j
        simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_apply,hj,Ne.symm hj]
    rw [mul_comm (MvPolynomial.X i) _,mul_assoc,MvPolynomial.X,MvPolynomial.monomial_mul]
    rw [mul_one,add_comm (d-Finsupp.single i 1) (Finsupp.single i 1),he]

/-- Exact physical lowering on a monomial, including the
a=M boundary where the scalar vanishes identically. -/
theorem lower_monomial {N : ℕ} (M : ℕ) (i : Fin (N+1))
    (d : Fin (N+1)→₀ℕ) (r : ℂ) :
    MvPolynomial.C (M:ℂ)*MvPolynomial.X i*MvPolynomial.monomial d r-
      (MvPolynomial.X i)^2*chargedPartial i (MvPolynomial.monomial d r)=
      MvPolynomial.C ((M:ℂ)-(d i:ℂ))*MvPolynomial.monomial (Finsupp.single i 1+d) r := by
  have he := euler_monomial i d r
  rw [pow_two,show (MvPolynomial.X i:P N)*MvPolynomial.X i*chargedPartial i (MvPolynomial.monomial d r)=MvPolynomial.X i*(MvPolynomial.X i*chargedPartial i (MvPolynomial.monomial d r)) by ring,he]
  have hX : (MvPolynomial.X i:P N)*MvPolynomial.monomial d r=
      MvPolynomial.monomial (Finsupp.single i 1+d) r := by
    rw [MvPolynomial.X,MvPolynomial.monomial_mul,one_mul]
  rw [mul_assoc,hX,show (MvPolynomial.X i:P N)*(MvPolynomial.C (d i:ℂ)*MvPolynomial.monomial d r)=
      MvPolynomial.C (d i:ℂ)*((MvPolynomial.X i)*MvPolynomial.monomial d r) by ring,
    hX,map_sub]
  ring

end FQHEResearch.JainA02FluxBasis
