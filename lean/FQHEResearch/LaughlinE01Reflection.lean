import FQHEResearch.LaughlinE01Alternating

/-! Reflection about the equator directly on the coefficients of Δ_N^m. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin
variable {N m : ℕ}

def parity (σ : Perm (Fin N)) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

theorem parity_mul (σ τ : Perm (Fin N)) : parity (σ * τ) = parity σ * parity τ := by
  simp [parity]

theorem parity_sq (σ : Perm (Fin N)) : parity σ ^ 2 = 1 := by
  rw [parity, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one,
    Int.cast_one]

theorem parity_ne (σ : Perm (Fin N)) : parity σ ≠ 0 := by
  intro h
  simpa [h] using parity_sq σ

def exponent (σ : Fin m → Perm (Fin N)) : Exp N := fun i => ∑ k, (σ k i).val

def weight (σ : Fin m → Perm (Fin N)) := ∏ k, parity (σ k)

theorem delta_expand (m N : ℕ) :
    Δ N ^ m = ∑ σ : Fin m → Perm (Fin N), monomial (idx (exponent σ)) (weight σ) := by
  have hp : Δ N ^ m = ∏ _ : Fin m, Δ N := by simp
  rw [hp, Δ, chargedVandermonde_perm_expansion, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, ← map_prod, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

theorem delta_coeff (m : ℕ) (q : Exp N) :
    coeff (idx q) (Δ N ^ m) =
      ∑ σ : Fin m → Perm (Fin N), if exponent σ = q then weight σ else 0 := by
  rw [delta_expand, coeff_sum]
  simp only [coeff_monomial, idx, EmbeddingLike.apply_eq_iff_eq]

theorem reflected_exp (σ : Fin m → Perm (Fin N)) (i : Fin N) :
    exponent (fun k => Fin.revPerm * σ k) i + exponent σ i = m*(N-1) := by
  rw [exponent, exponent, ← Finset.sum_add_distrib]
  have h (k : Fin m) : N - ((σ k i).val + 1) + (σ k i).val = N-1 := by omega
  simp [h]

theorem reflected_weight (σ : Fin m → Perm (Fin N)) :
    weight (fun k => Fin.revPerm * σ k) = parity (Fin.revPerm (n := N)) ^ m * weight σ := by
  simp [weight, parity_mul, Finset.prod_mul_distrib]

theorem reflected_coeff (m : ℕ) (q : Exp N) (hb : ∀ i, q i ≤ m*(N-1)) :
    coeff (idx (flip (m*(N-1)) q)) (Δ N ^ m) =
      parity (Fin.revPerm (n := N)) ^ m * coeff (idx q) (Δ N ^ m) := by
  let τ : Fin m → Perm (Fin N) := fun _ => Fin.revPerm
  rw [delta_coeff, delta_coeff, ← Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ => if exponent σ = flip (m*(N-1)) q then weight σ else 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he : exponent (τ * σ) = flip (m*(N-1)) q ↔ exponent σ = q := by
    constructor
    · intro h
      funext i
      have e := congrFun h i
      have hi := reflected_exp σ i
      change exponent (τ * σ) i + exponent σ i = _ at hi
      have := hb i
      unfold flip at e
      omega
    · intro h
      funext i
      have hi := reflected_exp σ i
      change exponent (τ * σ) i + exponent σ i = _ at hi
      rw [h] at hi
      unfold flip
      omega
  have hw : weight (τ * σ) = parity (Fin.revPerm (n := N)) ^ m * weight σ :=
    reflected_weight σ
  rw [Equiv.coe_mulLeft, if_congr he hw rfl, mul_ite, mul_zero]

end FQHEResearch.Laughlin
