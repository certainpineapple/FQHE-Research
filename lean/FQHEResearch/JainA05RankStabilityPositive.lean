import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! Paper I, §11, Eq. (min:pos). Positivity of the finite row-shift
system, including the sign from the paired exterior columns. -/

open Matrix
open scoped ComplexConjugate
namespace FQHEResearch.JainA05RankStability

variable {I M : Type*} [Fintype I]

private noncomputable def pairing (v : I → ℂ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun w := star v ⬝ᵥ w
  map_add' := dotProduct_add _
  map_smul' := fun c w => dotProduct_smul c _ w

private theorem pairing_self (v : I → ℂ) :
    pairing v v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  change star v ⬝ᵥ v = _
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self]

private theorem pairing_gram (A : Matrix I I ℂ) (v : I → ℂ) :
    pairing v (A *ᵥ (Aᴴ *ᵥ v)) = pairing (Aᴴ *ᵥ v) (Aᴴ *ᵥ v) := by
  change star v ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ v)) = star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v)
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

variable [Fintype M]

/-- The unit summand gives a strict lower bound even if the shifted
columns have a common nontrivial kernel. -/
theorem gram_vanishes (A : M → Matrix I I ℂ) (w : M → ℝ)
    (hw : ∀ m, 0 ≤ w m) (v : I → ℂ)
    (h : v + ∑ m, (w m : ℂ) • (A m *ᵥ ((A m)ᴴ *ᵥ v)) = 0) :
    v = 0 := by
  have he := congrArg (pairing v) h
  simp only [map_add, map_sum, map_smul, map_zero, pairing_gram, pairing_self,
    smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add,
    Complex.ofReal_eq_zero] at he
  have hnon : 0 ≤ ∑ m, w m * ∑ i, Complex.normSq (((A m)ᴴ *ᵥ v) i) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hw m)
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hzero : (∑ i, Complex.normSq (v i)) ≤ 0 :=
    (le_add_of_nonneg_right hnon).trans he.le
  funext i
  apply Complex.normSq_eq_zero.mp
  exact le_antisymm ((Finset.single_le_sum (f := fun i => Complex.normSq (v i))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans hzero)
    (Complex.normSq_nonneg _)

/-- The power-sum coefficient (-p)^ℓ/z and the exterior sign (-1)^ℓ
give p^ℓ/z. Here m ranges over the nonempty partitions in the cutoff,
and the empty partition contributes the separate vector v. -/
theorem signed_shift_vanishes (p : ℕ) (len z : M → ℕ)
    (A : M → Matrix I I ℂ) (hA : ∀ m, (A m)ᴴ = (A m)ᵀ) (v : I → ℂ)
    (h : v + ∑ m, ((-(p : ℂ)) ^ len m / (z m : ℂ)) •
      ((-1 : ℂ) ^ len m • (A m *ᵥ ((A m)ᵀ *ᵥ v))) = 0) : v = 0 := by
  let w (m : M) := (p : ℝ) ^ len m / (z m : ℝ)
  have hw (m : M) : 0 ≤ w m :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have he (m : M) :
      ((-(p : ℂ)) ^ len m / (z m : ℂ)) * (-1 : ℂ) ^ len m = (w m : ℂ) := by
    rw [div_mul_eq_mul_div, ← mul_pow, neg_mul_neg, mul_one]
    simp [w]
  apply gram_vanishes A w hw v
  simpa only [smul_smul, he, hA] using h

end FQHEResearch.JainA05RankStability
