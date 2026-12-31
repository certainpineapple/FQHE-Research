import FQHEResearch.JainK01Lower
import FQHEResearch.JainK01Rows

/-! Paper II, Appendix A1. Commuting physical lowering past an
ordered row. The input and output fluxes may differ. -/

open MvPolynomial Function
namespace FQHEResearch.JainK01LowerRows
open FQHEResearch
open JainK01Rows JainK01Tensor JainK01Lower JainA02RelativeIdeal
open JainA02FluxBasis JainA02FluxOperators

variable {N : ℕ}

noncomputable def lowerBracket (M L : ℕ) (A : Row) : Row :=
  fun b x => gain M x * A b (x-1) - ((L : ℂ)-b)*A (b+1) x

theorem lowerAt_apply (M L : ℕ) (i : Index N) (R : Index N → Row) (f : P N) :
    lowerAt i M (applyRows R f) = applyRows R (lowerLinear L {i} f) +
      applyRows (update R i (lowerBracket M L (R i))) f := by
  induction f using MvPolynomial.induction_on' with
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add,map_add]; abel
  | monomial d c =>
    have hl : lowerLinear L {i} (monomial d c) =
        monomial (Finsupp.single i 1 + d) (((L : ℂ)-d i)*c) := by
      change clusterLower L {i} _ = _
      rw [clusterLower,vectorField,Finset.sum_singleton,Finset.sum_singleton,
        lower_monomial,C_mul_monomial]
    funext x
    change gain M (x i) * applyRows R _ (dropAt i x) = _
    rw [Pi.add_apply,hl,apply_monomial,apply_monomial,apply_update,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => R j ((Finsupp.single i 1+d : Index N →₀ ℕ) j)
        (x j)) (Finset.mem_univ i)]
    have he : ∀ j ∈ Finset.univ.erase i, dropAt i x j = x j :=
      fun j hj => update_of_ne (Finset.mem_erase.mp hj).1 _ _
    have hd : ∀ j ∈ Finset.univ.erase i, (Finsupp.single i 1+d : Index N →₀ ℕ) j = d j := by
      intro j hj
      simp [Finsupp.single_apply,Ne.symm (Finset.mem_erase.mp hj).1]
    rw [Finset.prod_congr rfl (fun j hj => congrArg (R j (d j)) (he j hj)),
      Finset.prod_congr rfl (fun j hj => congrArg (fun a => R j a (x j)) (hd j hj))]
    simp only [dropAt,update_self,Finsupp.add_apply,Finsupp.single_eq_same,lowerBracket,
      add_comm 1 (d i)]
    ring

theorem lower_sum (L : ℕ) (f : P N) :
    ∑ i, lowerLinear L {i} f = clusterLower L Finset.univ f := by
  simp only [lowerLinear,LinearMap.coe_mk,AddHom.coe_mk,clusterLower,vectorField,
    Finset.sum_singleton,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]

theorem lower_apply (M L : ℕ) (R : Index N → Row) (f : P N) :
    lower N M (applyRows R f) = applyRows R (clusterLower L Finset.univ f) +
      ∑ i, applyRows (update R i (lowerBracket M L (R i))) f := by
  rw [lower,LinearMap.sum_apply]
  simp_rw [lowerAt_apply M L]
  rw [Finset.sum_add_distrib,← map_sum,lower_sum]

end FQHEResearch.JainK01LowerRows
