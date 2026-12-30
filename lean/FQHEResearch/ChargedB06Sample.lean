import FQHEResearch.JainA02PhysicalDelta

/-! Laurent-indexed ordinary coefficient lookup. Negative indices
produce zero. The Vandermonde determinant therefore acts by honest
finite differences without exceptional boundary clauses. -/

open MvPolynomial Equiv
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02PhysicalDelta

variable {n : ℕ}

noncomputable def index (a : Fin (n+1) → ℤ) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)

noncomputable def sample (v : P n) (a : Fin (n+1) → ℤ) : ℂ :=
  if ∀ i, 0 ≤ a i then coeff (index a) v else 0

theorem sample_nat (v : P n) (a : Fin (n+1) → ℕ) :
    sample v (fun i => a i) = coeff (Finsupp.equivFunOnFinite.symm a) v := by
  simp [sample,index]

theorem sample_nonneg {v : P n} {a : Fin (n+1) → ℤ} (h : sample v a ≠ 0) :
    ∀ i, 0 ≤ a i := by
  by_contra hn
  exact h (if_neg hn)

theorem sample_shift (v : P n) (a : Fin (n+1) → ℤ) (s : Fin (n+1) →₀ ℕ) (c : ℂ) :
    sample (monomial s c * v) a = c * sample v (fun i => a i - s i) := by
  have hh : (∀ i, 0 ≤ a i - s i) ↔ (∀ i, 0 ≤ a i) ∧ s ≤ index a := by
    constructor
    · intro h
      refine ⟨fun i => by have := h i; omega, fun i => ?_⟩
      change s i ≤ (a i).toNat
      have := h i
      omega
    · rintro ⟨h,hs⟩ i
      have he : s i ≤ (a i).toNat := hs i
      have := h i
      omega
  have he : index (fun i => a i - s i) = index a - s := by
    ext i
    rw [Finsupp.tsub_apply]
    change (a i - s i).toNat = (a i).toNat - s i
    omega
  unfold sample
  simp only [he,hh,coeff_monomial_mul']
  by_cases h : ∀ i, 0 ≤ a i <;> by_cases ht : s ≤ index a <;> simp [h,ht]

noncomputable def permExponent (σ : Perm (Fin (n+1))) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (σ i).val)

noncomputable def sgn {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : ℂ :=
  (Perm.sign σ : ℤ)

theorem delta_expansion (n : ℕ) :
    Delta n = ∑ σ : Perm (Fin (n+1)), monomial (permExponent σ) (sgn σ) := by
  rw [Delta_det, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [monomial_eq,Finsupp.prod_fintype]
  · simp only [sgn, map_intCast]
    rfl
  · simp

theorem sample_delta (v : P n) (a : Fin (n+1) → ℤ) :
    sample (Delta n * v) a =
      ∑ σ : Perm (Fin (n+1)), sgn σ * sample v (fun i => a i - (σ i).val) := by
  rw [delta_expansion, Finset.sum_mul]
  have hs (σ : Perm (Fin (n+1))) : sgn σ * sample v (fun i => a i - (σ i).val) =
      sample (monomial (permExponent σ) (sgn σ) * v) a :=
    (sample_shift v a (permExponent σ) (sgn σ)).symm
  simp_rw [hs]
  unfold sample
  by_cases h : ∀ i, 0 ≤ a i <;> simp [h,coeff_sum]

end FQHEResearch.ChargedB06
