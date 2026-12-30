import FQHEResearch.LaughlinE02Schur

/-! Evaluating a Schur column in independent one-particle tests gives
a Hankel minor, with the exact permutation multiplicity. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {a A b B : ℕ} {d : ℤ}

def mult (a : ℕ) : ℂ := Fintype.card (Perm (Fin a))

theorem mult_ne (a : ℕ) : mult a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

def minor (w : ℕ → Y) (q : Label b B d) :=
  (Matrix.of fun i j : Fin b => w (i.val + cols q j)).det

def probeCoeff (p : Label a A d) (w : ℕ → Y) (x : Exp b) :=
  coeff (tag p) (∏ i, w (x i))

theorem probe_select (p : Label a A d) (x : Exp a) :
    probeCoeff p (probe ℂ A) x = select p x := by
  by_cases h : ∀ i, x i < A
  · have he (i) : probe ℂ A (x i) = X (x i) := if_pos (h i)
    simp only [probeCoeff, he, mark_mono, coeff_monomial]
    by_cases hm : mark x = tag p <;> simp [select, hm, h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have he : ∏ j, probe ℂ A (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    simp [probeCoeff, he, select, h]

theorem minor_coeff (p : Label a A d) (q : Label b B d) (w : ℕ → Y) :
    coeff (tag p) (minor w q) =
      ∑ σ : Perm (Fin b), parity σ * probeCoeff p w (powers q σ 1) := by
  rw [minor, det_apply', coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [probeCoeff, ← coeff_C_mul, parity, map_intCast]
  rfl

theorem sum_one_perm (p : Label a A d) (q : Label b B d) (w : ℕ → Y) (τ : Perm (Fin b)) :
    ∑ σ : Perm (Fin b), parity σ * parity τ * probeCoeff p w (powers q σ τ) =
      coeff (tag p) (minor w q) := by
  rw [minor_coeff, ← Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ => parity σ * parity τ * probeCoeff p w (powers q σ τ))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Equiv.coe_mulRight, parity_mul, mul_assoc (parity σ), ← pow_two, parity_sq, mul_one]
  have he : ∏ i, w (powers q (σ * τ) τ i) = ∏ i, w (powers q σ 1 i) :=
    Equiv.prod_comp τ (fun i => w (powers q σ 1 i))
  rw [probeCoeff, he]
  rfl

theorem test_schur (p : Label a A d) (q : Label b B d) (w : ℕ → Y)
    (hw : ∀ n, B ≤ n → w n = 0) :
    ∑ x : Orb 2 b B d, schurWindow b B d x q * probeCoeff p w x.val =
      mult b * coeff (tag p) (minor w q) := by
  have h (x : Orb 2 b B d) :
      schurWindow b B d x q = coeff (idx x.val) (wave q) := rfl
  simp only [h, wave_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Orb 2 b B d))
    (t := Finset.univ (α := Perm (Fin b)))]
  have hh (σ τ : Perm (Fin b)) :
      ∑ x : Orb 2 b B d, (if powers q σ τ = x.val then parity σ * parity τ else 0) *
        probeCoeff p w x.val = parity σ * parity τ * probeCoeff p w (powers q σ τ) := by
    by_cases hb : ∀ i, powers q σ τ i < B
    · let y : Orb 2 b B d := ⟨powers q σ τ, hb, powers_size q σ τ⟩
      rw [Finset.sum_eq_single y]
      · rw [if_pos rfl]
      · intro x _ hx
        rw [if_neg (fun he => hx (Subtype.ext he.symm)), zero_mul]
      · simp
    · obtain ⟨i,hi⟩ := not_forall.mp hb
      have hz : ∏ j, w (powers q σ τ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (hw _ (le_of_not_gt hi))
      rw [probeCoeff, hz, coeff_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro x _
      have he : powers q σ τ ≠ x.val := by
        intro he
        exact hb (fun j => by rw [he]; exact x.property.1 j)
      rw [if_neg he, zero_mul]
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp only [sum_one_perm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mult]

end FQHEResearch.Laughlin.Boson
