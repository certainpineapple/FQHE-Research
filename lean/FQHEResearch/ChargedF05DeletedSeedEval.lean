import FQHEResearch.ChargedF05DeletedPairGeometry
import FQHEResearch.ChargedB02DistinctCenterNonzero
import FQHEResearch.JainA05RowPermutation

/-! The entire deleted two-pair symmetric seed has one exact
polynomial value for each surviving permutation. We retain their
common multiplicity rather than selecting a convenient normalization. -/
open MvPolynomial Equiv Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02PhysicalDelta JainA05RowPermutation OrderJump
attribute [local instance] Classical.propDecidable

theorem deleted_delta_sq_perm {N : ℕ} (z : Fin (N+1) → ℂ)
    (σ : Perm (Fin (N+1))) :
    eval (z ∘ σ) (Delta N)^2 = eval z (Delta N)^2 := by
  rw [← eval_rename,Delta_rename,map_mul,map_intCast]
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]

theorem deleted_delta_zero {N : ℕ} (z : Fin (N+1) → ℂ)
    (h : ¬Function.Injective z) : eval z (Delta N) = 0 := by
  rw [← charged_eq_Delta]
  exact not_not.mp (mt (chargedB02Delta_eval_ne_zero_iff z).mp h)

theorem deleted_delta_two (z : Fin 2 → ℂ) :
    eval z (Delta 1) = z 1-z 0 := by
  rw [Delta_det,Matrix.det_fin_two]
  simp [Matrix.vandermonde_apply]

def deletedMultiplicity (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Perm (Fin (n+6)))).filter
    (fun σ => Function.Injective (survivingLarge n σ))).card

theorem deleted_seed_eval (n : ℕ) (z : Fin (n+4) → ℂ)
    (σ : Perm (Fin (n+6))) :
    eval (z ∘ deletedPairCollapse n) (rename σ (seed (n+3))) =
      if Function.Injective (survivingLarge n σ) then
        eval z (Delta (n+3))^2 * (z 2-z 1)^(2*(n+3)) else 0 := by
  classical
  rw [eval_rename]
  unfold seed
  simp only [map_mul,eval_rename,map_pow]
  change eval (z ∘ survivingLarge n σ) (Delta (n+3))^2 *
    eval (z ∘ survivingSmall n σ) (Delta 1)^(2*(n+3)) = _
  by_cases h : Function.Injective (survivingLarge n σ)
  · rw [if_pos h]
    let e : Perm (Fin (n+4)) := Equiv.ofBijective _ ⟨h,Finite.surjective_of_injective h⟩
    change eval (z ∘ e) (Delta (n+3))^2 * _ = _
    rw [deleted_delta_sq_perm,deleted_delta_two]
    rcases survivingSmall_centers n σ h with ⟨h0,h1⟩|⟨h0,h1⟩
    · simp only [Function.comp_apply,h0,h1]
    · simp only [Function.comp_apply,h0,h1]
      rw [← neg_sub (z 2) (z 1),(even_two_mul (n+3)).neg_pow]
  · rw [if_neg h]
    have h' : ¬Function.Injective (z ∘ survivingLarge n σ) := by
      intro e
      apply h
      intro i j hij
      exact e (congrArg z hij)
    rw [deleted_delta_zero _ h',zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]

theorem deleted_symSeed_eval (n : ℕ) (z : Fin (n+4) → ℂ) :
    eval (z ∘ deletedPairCollapse n) (symSeed (n+3)) =
      (deletedMultiplicity n : ℂ) *
        (eval z (Delta (n+3))^2 * (z 2-z 1)^(2*(n+3))) := by
  classical
  unfold symSeed
  rw [map_sum]
  simp only [deleted_seed_eval]
  rw [← Finset.sum_filter]
  simp [deletedMultiplicity,nsmul_eq_mul]

end FQHEResearch.OrbitalWindow.Mark
