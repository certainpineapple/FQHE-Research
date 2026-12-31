import FQHEResearch.JainK01Alternant
import FQHEResearch.JainA07Jet

/-! Paper II, Appendix A1. Differentiating coefficient arrays and
commuting translation past arbitrary one-particle matrices. -/

open MvPolynomial Function
namespace FQHEResearch.JainK01Derivative
open FQHEResearch
open JainK01Tensor JainK01Alternant JainA02RelativeIdeal JainA02FluxBasis
open JainA02GlobalRaise JainA08Orbit

variable {N : ℕ}

def bump (i : Index N) (x : Exp N) : Exp N := update x i (x i+1)

noncomputable def partialArray (i : Index N) : Coeffs N →ₗ[ℂ] Coeffs N where
  toFun f x := ((x i : ℂ)+1) * f (bump i x)
  map_add' _ _ := by funext x; simp only [Pi.add_apply,mul_add]
  map_smul' c f := by funext x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm c]

noncomputable def total (N : ℕ) : Coeffs N →ₗ[ℂ] Coeffs N := ∑ i, partialArray i

theorem total_coordinates (f : P N) :
    total N (coordinates N f) = coordinates N (globalRaise f) := by
  unfold total globalRaise clusterRaise vectorField
  simp only [LinearMap.sum_apply,pow_zero,one_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext x
  change ((x i : ℂ)+1) * coeff (exponent (bump i x)) f =
    coeff (exponent x) (chargedPartial i f)
  rw [JainA07.partial_coeff]
  have he : exponent (bump i x) = Finsupp.single i 1 + exponent x := by
    ext j
    change bump i x j = Finsupp.single i 1 j + x j
    by_cases h : j = i
    · subst j; simp [bump,add_comm]
    · simp [bump,h,Finsupp.single_apply,Ne.symm h]
  rw [he]
  rfl

theorem total_alt (p : ℕ) (f : Coeffs N) :
    total N (alt N p f) = alt N p (total N f) := by
  funext x
  simp only [alt,total,partialArray,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : bump (σ i) x ∘ σ = bump i (x ∘ σ) := by
    funext j
    by_cases h : j = i
    · subst j; simp [bump]
    · simp [bump,h]
  rw [he,mul_left_comm]
  rfl

noncomputable def bracket (A : MatrixRow) : MatrixRow :=
  fun b x => ((x : ℂ)+1)*A b (x+1) - (b : ℂ)*A (b-1) x

theorem partialArray_apply (i : Index N) (R : Index N → MatrixRow) (f : P N) :
    partialArray i (applyRows R f) = applyRows R (chargedPartial i f) +
      applyRows (update R i (bracket (R i))) f := by
  induction f using MvPolynomial.induction_on' with
  | add _ _ h g => rw [map_add,map_add,h,g,chargedPartial_add,map_add,map_add]; abel
  | monomial d c =>
    funext x
    change ((x i : ℂ)+1) * applyRows R _ (bump i x) = _
    rw [Pi.add_apply,partial_monomial,C_mul_monomial,apply_monomial,apply_monomial,apply_update]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => R j ((d-Finsupp.single i 1 : Index N →₀ ℕ) j) (x j)) (Finset.mem_univ i)]
    have he : ∀ j ∈ Finset.univ.erase i, bump i x j = x j :=
      fun j hj => update_of_ne (Finset.mem_erase.mp hj).1 _ _
    have hd : ∀ j ∈ Finset.univ.erase i, (d-Finsupp.single i 1 : Index N →₀ ℕ) j = d j := by
      intro j hj
      simp [Finsupp.single_apply,Ne.symm (Finset.mem_erase.mp hj).1]
    rw [Finset.prod_congr rfl (fun j hj => congrArg (R j (d j)) (he j hj)),
      Finset.prod_congr rfl (fun j hj => congrArg (fun a => R j a (x j)) (hd j hj))]
    simp only [bump,update_self,Finsupp.tsub_apply,Finsupp.single_eq_same,bracket]
    ring

end FQHEResearch.JainK01Derivative
