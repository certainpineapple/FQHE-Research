import FQHEResearch.JainA05RankStabilityExterior
import FQHEResearch.JainA05RankStabilityPositive

/-! Paper I, §11. Transport the signed complement in the exterior
tensor equation to the positive row-shift system. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {K J M : Type*} [LinearOrder K] [Fintype K]

noncomputable def complement (v : Finset K → ℂ) (s : Finset K) : ℂ :=
  orientation sᶜ * v sᶜ

noncomputable def pull : (Finset K → ℂ) →ₗ[ℂ] (Finset K → ℂ) where
  toFun v s := orientation s * v sᶜ
  map_add' x y := by funext s; simp [mul_add]
  map_smul' c x := by funext s; simp; ring

theorem pull_complement (v : Finset K → ℂ) : pull (complement v) = v := by
  funext s
  change orientation s * (orientation sᶜᶜ * v sᶜᶜ) = v s
  rw [compl_compl, ← mul_assoc, orientation_sq, one_mul]

theorem pull_action (A : Matrix (Finset K) (Finset K) ℂ) (v : Finset K → ℂ) :
    pull (A *ᵥ complement v) = paired A *ᵥ v := by
  funext t
  change orientation t * (∑ s, A tᶜ s * complement v s) = ∑ s, paired A t s * v s
  let e : Equiv.Perm (Finset K) := ⟨HasCompl.compl, HasCompl.compl, compl_compl, compl_compl⟩
  rw [← Equiv.sum_comp e (fun s => A tᶜ s * complement v s), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  change orientation t * (A tᶜ sᶜ * (orientation sᶜᶜ * v sᶜᶜ)) = _
  rw [compl_compl, paired_apply]
  ring

/-- A word of one-body shifts acting on the exterior basis. -/
noncomputable def word (R : J → Matrix K K ℂ) (u : List J) :
    Matrix (Finset K) (Finset K) ℂ :=
  (u.map fun j => rho (R j)).prod

private theorem word_cons (R : J → Matrix K K ℂ) (j : J) (u : List J) :
    word R (j :: u) = rho (R j) * word R u := rfl

theorem paired_word (R : J → Matrix K K ℂ) (htr : ∀ j, (R j).trace = 0) (u : List J) :
    paired (word R u) = (-1 : ℂ)^u.length • word (fun j => (R j)ᵀ) u := by
  induction u with
  | nil => simp [word, paired_one]
  | cons j u ih =>
    rw [word_cons, word_cons, paired_mul, paired_rho, htr j, ih]
    simp [pow_succ, Matrix.mul_smul]

theorem word_real (R : J → Matrix K K ℂ)
    (hr : ∀ j a b, star (R j a b) = R j a b) (u : List J) :
    (word R u)ᴴ = (word R u)ᵀ := by
  induction u with
  | nil => simp [word]
  | cons j u ih =>
    have hj : (rho (R j))ᴴ = (rho (R j))ᵀ := by
      ext t s
      exact rho_star (R j) (hr j) s t
    rw [word_cons, Matrix.conjTranspose_mul, Matrix.transpose_mul, ih, hj]

/-- Starting from the projected exterior tensor, both signs cancel
for every partition, so the covector on the low rows must vanish.
The columns outside the chosen exterior degree may be set to zero. -/
theorem paired_shifts_vanish [Fintype M] (p : ℕ) (parts : M → List J) (z : M → ℕ)
    (R : J → Matrix K K ℂ) (htr : ∀ j, (R j).trace = 0)
    (hr : ∀ j a b, star (R j a b) = R j a b) (v : Finset K → ℂ)
    (h : complement v + ∑ m, ((-(p : ℂ))^(parts m).length / (z m : ℂ)) •
      (word R (parts m) *ᵥ complement ((word (fun j => (R j)ᵀ) (parts m))ᵀ *ᵥ v)) = 0) :
    v = 0 := by
  have he := congrArg pull h
  simp only [map_add, map_sum, map_smul, map_zero, pull_complement, pull_action,
    paired_word R htr, Matrix.smul_mulVec_assoc] at he
  exact signed_shift_vanishes p (fun m => (parts m).length) z
    (fun m => word (fun j => (R j)ᵀ) (parts m))
    (fun m => word_real _ (fun j a b => hr j b a) (parts m)) v he

end FQHEResearch.JainA05RankStability.Exterior
