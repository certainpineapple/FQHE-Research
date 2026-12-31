import FQHEResearch.JainK01Alternant

/-! Paper II, Appendix A2. The actual determinant acting on Δ²
is a contraction of three independently signed permutations. -/

open Equiv MvPolynomial
namespace FQHEResearch.JainK01Expansion
open FQHEResearch
open JainK01Tensor JainK01Alternant JainA02RelativeIdeal JainA02PhysicalDelta JainA08Orbit

variable {N m : ℕ}

noncomputable def triple (R : Fin m → MatrixRow) (a b x : Fin m → ℕ) : ℂ :=
  ∑ σ : Perm (Fin m), character 2 σ *
    ∑ π : Perm (Fin m), character 2 π *
      ∑ ρ : Perm (Fin m), character 2 ρ * ∏ i, R (σ i) (a (π i) + b (ρ i)) (x i)

noncomputable def powers (σ : Perm (Index N)) : Index N →₀ ℕ :=
  exponent fun i => (σ i).val

theorem delta_signed (N : ℕ) :
    Delta N = ∑ σ : Perm (Index N), monomial (powers σ) (character 2 σ) := by
  rw [Delta_det,← Matrix.det_transpose,Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply,character,show 2-1=1 from rfl,
    pow_one,map_intCast]
  rfl

theorem jastrow_expansion (R : Index N → MatrixRow) (x : Exp N) :
    applyRows R (Delta N ^ 2) x =
      ∑ π : Perm (Index N), character 2 π *
        ∑ ρ : Perm (Index N), character 2 ρ *
          ∏ i, R i ((π i).val + (ρ i).val) (x i) := by
  rw [pow_two,delta_signed,Finset.sum_mul,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.mul_sum,map_sum,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [monomial_mul,apply_monomial,mul_assoc]
  rfl

theorem slater_expansion (R : Index N → MatrixRow) (x : Exp N) :
    slater R (Delta N ^ 2) x = triple R Fin.val Fin.val x := by
  rw [slater,Finset.sum_apply,triple]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,jastrow_expansion]
  rfl

end FQHEResearch.JainK01Expansion
