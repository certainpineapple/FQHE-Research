import FQHEResearch.LaughlinE02Equality

/-! Schur polynomials by the bialternant formula. The columns used in
(X.D) are Δ² s_λ = Δ times the alternant with powers λᵢ + i. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {a A : ℕ} {d : ℤ}

local instance : NoZeroDivisors (P a) := finiteMvPolynomial_noZeroDivisors ℂ a

def alternant (q : Label a A d) := alt (mono (cols q))

def schur (q : Label a A d) : P a :=
  (delta_dvd_alt (mono (cols q))).choose

theorem schur_eq (q : Label a A d) :
    Δ a * schur q = alternant q := (delta_dvd_alt _).choose_spec.symm

theorem schur_symmetric (q : Label a A d) : Symmetric (schur q) := by
  intro σ
  induction σ using Perm.swap_induction_on with
  | one => exact rename_id_apply _
  | swap_mul σ i j h ih =>
    change rename (swap i j ∘ σ) _ = _
    rw [← rename_rename, ih]
    apply mul_left_cancel₀ (delta_ne a)
    have he := swap_alt (mono (cols q)) i j h
    change rename (swap i j) (alternant q) = -alternant q at he
    rw [← schur_eq, map_mul, rename_delta, Perm.sign_swap h, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_inj] at he
    exact he

theorem alternant_expansion (q : Label a A d) :
    alternant q = ∑ τ : Perm (Fin a), C (parity τ) * mono (cols q ∘ τ) := by
  rw [alternant, alt, ← Equiv.sum_comp (Equiv.inv (Perm (Fin a)))
    (fun τ : Perm (Fin a) => ((Perm.sign τ : ℤ) : ℂ) • rename τ (mono (cols q)))]
  apply Finset.sum_congr rfl
  intro τ _
  change ((Perm.sign τ⁻¹ : ℤ) : ℂ) • rename (τ⁻¹ : Perm (Fin a)) (mono (cols q)) = _
  rw [rename_mono, Perm.sign_inv, C_mul']
  rfl

theorem schur_det (q : Label a A d) :
    Δ a * schur q =
      (Matrix.of fun i j : Fin a => (X i : P a) ^ cols q j).det := by
  rw [schur_eq, alternant_expansion, ← det_transpose, det_apply']
  apply Finset.sum_congr rfl
  intro τ _
  rw [mono, monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_one, one_mul, parity, map_intCast]
  rfl

def wave (q : Label a A d) := Δ a ^ 2 * schur q

def schurWindow (a A : ℕ) (d : ℤ) : Matrix (Orb 2 a A d) (Label a A d) ℂ :=
  windowMatrix 2 A d schur

def powers (q : Label a A d) (σ τ : Perm (Fin a)) : Exp a :=
  fun i => (σ i).val + cols q (τ i)

theorem wave_coeff (q : Label a A d) (x : Exp a) :
    coeff (idx x) (wave q) = ∑ σ : Perm (Fin a), ∑ τ : Perm (Fin a),
      if powers q σ τ = x then parity σ * parity τ else 0 := by
  have h : Δ a = ∑ σ : Perm (Fin a), C (parity σ) * mono (fun i => (σ i).val) := by
    rw [Δ, chargedVandermonde_perm_expansion]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mono, monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_one, one_mul]
    rfl
  rw [wave, pow_two, mul_assoc, schur_eq, h, alternant_expansion, Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [mul_mul_mul_comm, ← map_mul, mono_mul, coeff_C_mul, mono, coeff_monomial]
  change _ * (if idx (powers q σ τ) = idx x then _ else _) = _
  simp [idx]

theorem powers_size (q : Label a A d) (σ τ : Perm (Fin a)) :
    size (powers q σ τ) = root 2 a + (d : ℤ) := by
  have he (π : Perm (Fin a)) : ∑ i, ((π i).val : ℤ) = a.choose 2 := by
    rw [Equiv.sum_comp π (fun j => (j.val : ℤ)), ← Nat.cast_sum, sum_indices]
  have ht : ∑ i, (q.val (τ i) : ℤ) = d :=
    (Equiv.sum_comp τ (fun i => (q.val i : ℤ))).trans q.property.2.2.2
  simp only [size, powers, cols, Nat.cast_add, Finset.sum_add_distrib, he, ht,
    root, Nat.cast_mul, Nat.cast_ofNat]
  ring

end FQHEResearch.Laughlin.Boson
