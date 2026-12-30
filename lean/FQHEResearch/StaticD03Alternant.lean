import FQHEResearch.StaticD03Positive

/-! The normalized occupation matrix. For a permutation-invariant
labelled kernel the two exchange sums reduce to one. -/

namespace FQHEResearch.StaticD03.Sphere
open Equiv
noncomputable section

variable {S U : Type} [Fintype S] [DecidableEq S]

def character (p : ℕ) (σ : Perm S) : ℝ := ((Perm.sign σ : ℤ) : ℝ) ^ (p-1)

theorem character_mul (p : ℕ) (σ τ : Perm S) :
    character p (σ * τ) = character p σ * character p τ := by
  simp [character, mul_pow]

theorem character_sq (p : ℕ) (σ : Perm S) : character p σ * character p σ = 1 := by
  rw [character, ← mul_pow, ← Int.cast_mul, ← Units.val_mul]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

theorem character_one (p : ℕ) : character p (1 : Perm S) = 1 := by simp [character]

def invariant (K : (S → U) → (S → U) → ℝ) :=
  ∀ (x y : S → U) (σ : Perm S), K (x ∘ σ) (y ∘ σ) = K x y

def signedSum (p : ℕ) (K : (S → U) → (S → U) → ℝ) (x y : S → U) :=
  ∑ σ : Perm S, character p σ * K x (y ∘ σ)

def occupation (p : ℕ) (K : (S → U) → (S → U) → ℝ) (x y : S → U) :=
  (∑ σ : Perm S, ∑ τ : Perm S,
    character p σ * character p τ * K (x ∘ σ) (y ∘ τ)) / Fintype.card (Perm S)

theorem occupation_pos (p : ℕ) {K : (S → U) → (S → U) → ℝ} (h : PSD K) :
    PSD (occupation p K) := by
  have hh := h.combine (fun (x : S → U) (σ : Perm S) => x ∘ σ) (fun _ => character p)
  simpa only [occupation, inv_mul_eq_div] using
    hh.scale (show 0 ≤ (Fintype.card (Perm S) : ℝ)⁻¹ by positivity)

theorem occupation_eq (p : ℕ) {K : (S → U) → (S → U) → ℝ} (h : invariant K)
    (x y : S → U) : occupation p K x y = signedSum p K x y := by
  have he (σ : Perm S) :
      (∑ τ : Perm S, character p σ * character p τ * K (x ∘ σ) (y ∘ τ)) =
      signedSum p K x y := by
    symm
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ ?_
    intro τ
    change _ = character p σ * character p (τ * σ) * K (x ∘ σ) ((y ∘ τ) ∘ σ)
    rw [h, character_mul, mul_left_comm, character_sq, mul_one]
  rw [occupation, Finset.sum_congr rfl (fun σ _ => he σ), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem occupation_add (p : ℕ) (K L : (S → U) → (S → U) → ℝ) (x y : S → U) :
    occupation p (fun a b => K a b + L a b) x y = occupation p K x y + occupation p L x y := by
  simp only [occupation, mul_add, Finset.sum_add_distrib, add_div]

theorem occupation_symm (p : ℕ) {K : (S → U) → (S → U) → ℝ} (h : ∀ x y, K x y = K y x)
    (x y : S → U) : occupation p K x y = occupation p K y x := by
  unfold occupation
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [h, mul_comm (character p _)]

end
end FQHEResearch.StaticD03.Sphere