import FQHEResearch.JainA02FluxOperators
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Star.BigOperators

open scoped BigOperators
namespace FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators

noncomputable def realWeight {N M : ℕ} (a : Config N M) : ℝ :=
  ∏ i,1/(Nat.choose M (a i).val:ℝ)

theorem weight_eq_real {N M : ℕ} (a : Config N M) :
    configWeight N M a=(realWeight a:ℂ) := by
  unfold configWeight realWeight orbitalWeight
  push_cast
  rfl

theorem realWeight_pos {N M : ℕ} (a : Config N M) :
    0<realWeight a := by
  unfold realWeight
  apply Finset.prod_pos
  intro i hi
  have hp : 0<(Nat.choose M (a i).val:ℝ) := by
    exact_mod_cast Nat.choose_pos (by have h:=(a i).isLt; omega : (a i).val≤M)
  exact div_pos zero_lt_one hp

noncomputable def sqrtWeight {N M : ℕ} (a : Config N M) : ℂ :=
  (Real.sqrt (realWeight a):ℂ)

theorem sqrtWeight_ne_zero {N M : ℕ} (a : Config N M) : sqrtWeight a≠0 := by
  unfold sqrtWeight
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (realWeight_pos a)))

theorem sqrtWeight_star_square {N M : ℕ} (a : Config N M) :
    star (sqrtWeight a)*sqrtWeight a=configWeight N M a := by
  rw [weight_eq_real]
  unfold sqrtWeight
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
  congr 1
  exact Real.mul_self_sqrt (realWeight_pos a).le

noncomputable def weightedInner {N M : ℕ} (f g : FluxSpace N M) : ℂ :=
  ∑ a,star (coeffVector f a)*configWeight N M a*coeffVector g a

/-- Actual adjoint in the physical sphere monomial inner product,
up to the common positive overall normalization. -/
theorem weighted_raise_lower {N M : ℕ} (S : Finset (Fin (N+1))) (f g : FluxSpace N M) :
    weightedInner (raiseFlux S f) g=weightedInner f (lowerFlux S g) := by
  classical
  unfold weightedInner
  simp only [raiseFlux_coeff,lowerFlux_coeff,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h:=cluster_matrix_adjoint S a b
  calc
    star (coeffVector f a)*star (raiseMatrix S b a)*configWeight N M b*coeffVector g b =
      star (coeffVector f a)*(star (raiseMatrix S b a)*configWeight N M b)*coeffVector g b := by ring
    _ = star (coeffVector f a)*configWeight N M a*(lowerMatrix S a b*coeffVector g b) := by rw [h]; ring

theorem weighted_z {N M : ℕ} (S : Finset (Fin (N+1))) (f g : FluxSpace N M) :
    weightedInner (zFlux S f) g=weightedInner f (zFlux S g) := by
  unfold weightedInner
  simp only [zFlux_coeff,star_mul]
  apply Finset.sum_congr rfl
  intro a _
  have h : star (configTwiceZ S a)=configTwiceZ S a := by
    unfold configTwiceZ
    simp
  rw [h]
  ring

/-- Exact physical normalized coordinates: multiply every
monomial coefficient by its positive square-root norm. -/
noncomputable def weightedCoeffEquiv (N M : ℕ) :
    FluxSpace N M ≃ₗ[ℂ] (Config N M→ℂ) :=
  (fluxCoeffEquiv N M).trans
  { toFun := fun v a=>sqrtWeight a*v a
    invFun := fun v a=>v a/sqrtWeight a
    left_inv := by intro v; funext a; simp only; field_simp [sqrtWeight_ne_zero a]
    right_inv := by intro v; funext a; simp only; field_simp [sqrtWeight_ne_zero a]
    map_add' := by intro v w; funext a; change sqrtWeight a*(v a+w a)=sqrtWeight a*v a+sqrtWeight a*w a; ring
    map_smul' := by intro r v; funext a; change _*(r*_)=r*_; ring }

theorem weightedCoeffEquiv_apply {N M : ℕ} (f : FluxSpace N M) (a : Config N M) :
    weightedCoeffEquiv N M f a=sqrtWeight a*coeffVector f a := rfl

theorem inner_weighted_coeff {N M : ℕ} (f g : FluxSpace N M) :
    (∑ a,star (weightedCoeffEquiv N M f a)*weightedCoeffEquiv N M g a)=weightedInner f g := by
  unfold weightedInner
  simp only [weightedCoeffEquiv_apply,star_mul]
  apply Finset.sum_congr rfl
  intro a _
  calc
    star (coeffVector f a)*star (sqrtWeight a)*(sqrtWeight a*coeffVector g a)=
      star (coeffVector f a)*(star (sqrtWeight a)*sqrtWeight a)*coeffVector g a := by ring
    _ = _ := by rw [sqrtWeight_star_square]

end FQHEResearch.JainA02FluxHilbert
