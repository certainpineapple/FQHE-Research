import FQHEResearch.JainA05RankStabilitySigns
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Algebra.Module.BigOperators

/-! Paper I, §11. Paired action on the occupied row basis.
All exterior degrees are kept in one matrix. Every elementary
replacement preserves the cardinality of the occupied set. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {K : Type*} [LinearOrder K]

/-- Exterior action of the matrix unit sending row j to row i. -/
noncomputable def elementary (i j : K) : Matrix (Finset K) (Finset K) ℂ :=
  Matrix.of fun t s =>
    if j ∈ s ∧ (i ∉ s ∨ i = j) ∧ t = insert i (s.erase j)
    then insertion i (s.erase j) * insertion j (s.erase j)
    else 0

theorem elementary_card {i j : K} {t s : Finset K} (h : elementary i j t s ≠ 0) :
    t.card = s.card := by
  simp only [elementary, of_apply] at h
  split_ifs at h with he
  · obtain ⟨hj, hi, rfl⟩ := he
    have hi' : i ∉ s.erase j := by
      rcases hi with hi | rfl
      · exact fun hm => hi (Finset.mem_erase.mp hm).2
      · exact Finset.not_mem_erase _ _
    rw [Finset.card_insert_of_not_mem hi', Finset.card_erase_add_one hj]
  · exact False.elim (h rfl)

private theorem elementary_diag (i : K) (t s : Finset K) :
    elementary i i t s = if t = s ∧ i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · simp [elementary, hi, Finset.insert_erase hi, insertion_sq]
  · simp [elementary, hi]

theorem elementary_star (i j : K) (t s : Finset K) :
    star (elementary i j t s) = elementary i j t s := by
  simp only [elementary, of_apply]
  split <;> simp [StarMul.star_mul, insertion_star, mul_comm]

variable [Fintype K]

/-- Transport a matrix on the complementary exterior basis back to
the original basis using the two oriented complements. -/
noncomputable def paired :
    Matrix (Finset K) (Finset K) ℂ →ₗ[ℂ] Matrix (Finset K) (Finset K) ℂ where
  toFun A := Matrix.of fun t s => orientation t * orientation s * A tᶜ sᶜ
  map_add' A B := by ext; simp [mul_add]
  map_smul' c A := by ext; simp; ring

theorem paired_apply (A : Matrix (Finset K) (Finset K) ℂ) (t s : Finset K) :
    paired A t s = orientation t * orientation s * A tᶜ sᶜ := rfl

theorem paired_one : paired (1 : Matrix (Finset K) (Finset K) ℂ) = 1 := by
  ext t s
  by_cases h : t = s
  · subst t
    simp [paired_apply, orientation_sq]
  · simp [paired_apply, Matrix.one_apply, h]

theorem paired_mul (A B : Matrix (Finset K) (Finset K) ℂ) :
    paired (A * B) = paired A * paired B := by
  ext t s
  rw [paired_apply, Matrix.mul_apply, Matrix.mul_apply]
  let e : Equiv.Perm (Finset K) := ⟨HasCompl.compl, HasCompl.compl, compl_compl, compl_compl⟩
  rw [← Equiv.sum_comp e (fun u => A tᶜ u * B u sᶜ), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [paired_apply, paired_apply]
  change orientation t * orientation s * (A tᶜ uᶜ * B uᶜ sᶜ) = _
  calc
    _ = (orientation u * orientation u) *
        (orientation t * orientation s * (A tᶜ uᶜ * B uᶜ sᶜ)) := by rw [orientation_sq, one_mul]
    _ = _ := by ring

theorem paired_elementary (i j : K) :
    paired (elementary i j) =
      (if i = j then (1 : ℂ) else 0) • (1 : Matrix (Finset K) (Finset K) ℂ) -
        elementary j i := by
  ext t s
  rw [paired_apply]
  by_cases hij : i = j
  · subst j
    by_cases ht : t = s
    · subst t
      by_cases hi : i ∈ s <;> simp [elementary_diag, orientation_sq, hi]
    · simp [elementary_diag, ht, Matrix.one_apply]
  have hswap : (insert j (s.erase i))ᶜ = insert i (sᶜ.erase j) := by
    rw [Finset.compl_insert, Finset.compl_erase, Finset.erase_insert_of_ne hij]
  have ht : tᶜ = insert i (sᶜ.erase j) ↔ t = insert j (s.erase i) := by
    rw [← hswap, compl_inj_iff]
  simp only [hij, if_false, zero_smul, zero_sub, Matrix.neg_apply, elementary, of_apply,
    Finset.mem_compl, not_not, or_false, Ne.symm hij, ht]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [hj]
    · by_cases he : t = insert j (s.erase i)
      · subst t
        simpa [hi, hj] using replacement_sign hi hj
      · simp [he]
  · simp [hi]

/-- One-body action summed over occupied rows, in exterior coordinates. -/
noncomputable def rho (R : Matrix K K ℂ) : Matrix (Finset K) (Finset K) ℂ :=
  ∑ i, ∑ j, R i j • elementary i j

theorem paired_rho (R : Matrix K K ℂ) :
    paired (rho R) = R.trace • (1 : Matrix (Finset K) (Finset K) ℂ) - rho Rᵀ := by
  simp only [rho, map_sum, map_smul, paired_elementary, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp [Matrix.trace, smul_smul, mul_ite, Finset.sum_smul]
  · rw [Finset.sum_comm]
    rfl

theorem rho_star (R : Matrix K K ℂ) (hr : ∀ i j, star (R i j) = R i j) (s t : Finset K) :
    star (rho R s t) = rho R s t := by
  simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, StarMul.star_mul,
    hr, elementary_star, mul_comm]

end FQHEResearch.JainA05RankStability.Exterior
