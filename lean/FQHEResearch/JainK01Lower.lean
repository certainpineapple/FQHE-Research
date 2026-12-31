import FQHEResearch.JainK01Alternant
import FQHEResearch.JainA02FluxOperators

/-! Paper II, Appendix A1. Physical lowering on the unbounded
coefficient functions. The missing preimage at exponent zero is zero. -/

open MvPolynomial Function
namespace FQHEResearch.JainK01Lower
open FQHEResearch
open JainK01Tensor JainK01Alternant JainA02RelativeIdeal
open JainA02FluxBasis JainA02FluxOperators JainA02HighestWeightDegree

variable {N : ℕ}

def dropAt (i : Index N) (x : Exp N) : Exp N := update x i (x i-1)

noncomputable def gain (M x : ℕ) : ℂ := if x = 0 then 0 else (M : ℂ)+1-x

noncomputable def lowerAt (i : Index N) (M : ℕ) : Coeffs N →ₗ[ℂ] Coeffs N where
  toFun f x := gain M (x i) * f (dropAt i x)
  map_add' _ _ := by funext x; simp only [Pi.add_apply,mul_add]
  map_smul' c f := by funext x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm c]

noncomputable def lower (N M : ℕ) : Coeffs N →ₗ[ℂ] Coeffs N := ∑ i, lowerAt i M

theorem drop_exponent (i : Index N) (x : Exp N) :
    exponent (dropAt i x) = exponent x - Finsupp.single i 1 := by
  ext j
  rw [Finsupp.tsub_apply]
  change dropAt i x j = x j - Finsupp.single i 1 j
  by_cases h : j = i
  · subst j; simp [dropAt]
  · simp [dropAt,h,Finsupp.single_apply,Ne.symm h]

theorem lowerAt_coordinates (M : ℕ) (i : Index N) (f : P N) :
    lowerAt i M (coordinates N f) =
      coordinates N (C (M : ℂ) * X i * f - X i ^ 2 * chargedPartial i f) := by
  funext x
  change gain M (x i) * coeff (exponent (dropAt i x)) f =
    coeff (exponent x) (C (M : ℂ) * X i * f - X i ^ 2 * chargedPartial i f)
  have he (d : Index N →₀ ℕ) :
      coeff d (X i * chargedPartial i f) = (d i : ℂ)*coeff d f := by
    simpa [vectorField,subsetDegree] using vector_euler_coeff {i} f d
  rw [mul_assoc,pow_two,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul',coeff_X_mul',drop_exponent]
  simp only [Finsupp.mem_support_iff]
  have hx : exponent x i = x i := rfl
  rw [hx]
  by_cases h : x i = 0
  · simp [h,gain]
  rw [if_pos h,if_pos h,he,Finsupp.tsub_apply,Finsupp.single_eq_same,hx,
    Nat.cast_sub (by omega : 1 ≤ x i),gain,if_neg h,Nat.cast_one]
  ring

theorem lower_coordinates (M : ℕ) (f : P N) :
    lower N M (coordinates N f) = coordinates N (clusterLower M Finset.univ f) := by
  rw [lower,LinearMap.sum_apply,clusterLower,Finset.mul_sum,Finset.sum_mul,vectorField,
    ← Finset.sum_sub_distrib,map_sum]
  exact Finset.sum_congr rfl fun i _ => lowerAt_coordinates M i f

theorem lower_alt (p M : ℕ) (f : Coeffs N) :
    lower N M (alt N p f) = alt N p (lower N M f) := by
  funext x
  simp only [alt,lower,lowerAt,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : dropAt (σ i) x ∘ σ = dropAt i (x ∘ σ) := by
    funext j
    by_cases h : j = i
    · subst j; simp [dropAt]
    · simp [dropAt,h]
  rw [he,mul_left_comm]
  rfl

end FQHEResearch.JainK01Lower
