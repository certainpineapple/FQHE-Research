import FQHEResearch.LaughlinE01Pairing

/-! Odd powers. Multiplication by one more Δ detects all alternating
coefficients in the same window, by duality with alternating tests. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin
variable {s : ℕ}

def alt (g : P s) :=
  ∑ σ : Perm (Fin s), ((Perm.sign σ : ℤ) : ℂ) • rename σ g

theorem swap_alt (g : P s) (i j : Fin s) (h : i ≠ j) :
    rename (swap i j) (alt g) = -alt g := by
  let τ := swap i j
  rw [alt, map_sum, ← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Perm (Fin s) =>
    ((Perm.sign σ : ℤ) : ℂ) • rename σ g), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [map_smul, rename_rename, Equiv.coe_mulLeft, map_mul, τ, Perm.sign_swap h,
    Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, Int.cast_neg, neg_smul, neg_neg]
  rfl

theorem delta_dvd_alt (g : P s) : Δ s ∣ alt g := by
  apply chargedVandermonde_dvd_of_coincidences
  intro i j hij
  have hc : chargedCollapse i j ∘ swap i j = chargedCollapse i j := by
    funext k
    by_cases hi : k = i
    · subst k; simp [chargedCollapse]
    by_cases hj : k = j
    · subst k; simp [chargedCollapse]
    simp [swap_apply_of_ne_of_ne hi hj]
  have e := congrArg (rename (chargedCollapse i j) : P s →ₐ[ℂ] P s)
    (swap_alt g i j hij.ne)
  rw [rename_rename, hc, map_neg] at e
  ext q
  rw [coeff_zero]
  have he := congrArg (coeff q) e
  rw [coeff_neg] at he
  exact (mul_eq_zero.mp (by rw [two_mul, ← sub_neg_eq_add, ← he, sub_self] :
    (2 : ℂ) * coeff q (rename (chargedCollapse i j) (alt g)) = 0)).resolve_left two_ne_zero

theorem top_alt (L : ℕ) (F g : P s)
    (hf : ∀ σ : Perm (Fin s), rename σ F = ((Perm.sign σ : ℤ) : P s) * F) :
    top L (F * alt g) = Fintype.card (Perm (Fin s)) • top L (F * g) := by
  rw [alt, Finset.mul_sum, map_sum]
  have ht (σ : Perm (Fin s)) :
      top L (F * (((Perm.sign σ : ℤ) : ℂ) • rename σ g)) = top L (F * g) := by
    rw [Algebra.smul_def, map_intCast, ← mul_assoc, mul_comm F, ← hf, ← map_mul, top_rename]
  simp only [ht, Finset.sum_const, Finset.card_univ]

theorem detect_odd (L : ℕ) (F : P s)
    (hf : ∀ σ : Perm (Fin s), rename σ F = ((Perm.sign σ : ℤ) : P s) * F)
    (hz : ∀ g : P s, top L (Δ s * F * g) = 0) (p : P s) :
    top L (F * p) = 0 := by
  have he : top L (F * alt p) = 0 := by
    obtain ⟨g, hg⟩ := delta_dvd_alt p
    rw [hg, ← mul_assoc, mul_comm F, hz]
  rw [top_alt L F p hf, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def flip (L : ℕ) (q : Exp s) : Exp s := fun j => L - q j

theorem top_read (L : ℕ) (p : P s) (q : Exp s) (h : ∀ j, q j ≤ L) :
    top L (p * mono (flip L q)) = coeff (idx q) p := by
  have he : idx (fun _ : Fin s => L) = idx q + idx (flip L q) := by
    ext i
    simp [idx, flip, Nat.add_sub_of_le (h i)]
  rw [top, lcoeff_apply, he, mono, coeff_mul_monomial, mul_one]

theorem top_out (L : ℕ) (p : P s) (q : Exp s) (h : ¬ ∀ j, q j ≤ L) :
    top L (p * mono q) = 0 := by
  rw [top, lcoeff_apply, mono, coeff_mul_monomial', if_neg]
  exact fun he => h (fun j => he j)

end FQHEResearch.Laughlin
