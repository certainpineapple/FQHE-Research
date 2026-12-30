import FQHEResearch.LaughlinE02Tests

/-! Extract ordinary monomial coefficients in the two sets of tests. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a A b : ℕ} {d : ℤ}

def entry (p q : Label a A d) : XY →+ ℂ :=
  (coeffAddMonoidHom (tag q)).comp (coeffAddMonoidHom (tag p))

theorem entry_apply (p q : Label a A d) (f : XY) :
    entry p q f = coeff (tag q) (coeff (tag p) f) := rfl

theorem entry_scalar (p q : Label a A d) (z : ℂ) (f : XY) :
    entry p q (C (C z) * f) = z * entry p q f := by
  rw [entry_apply, coeff_C_mul, coeff_C_mul, entry_apply]

theorem entry_signed (p q : Label a A d) (σ τ : Perm (Fin N)) (f : XY) :
    entry p q (eps XY σ * eps XY τ * f) =
      parity σ * parity τ * entry p q f := by
  rw [← entry_scalar, map_mul C, map_mul C, parity, parity]
  simp only [map_intCast, eps]

def select (p : Label a A d) (x : Exp a) : ℂ :=
  if (∀ i, x i < A) ∧ mark x = tag p then 1 else 0

theorem entry_separated (p q : Label a A d) (x : Exp a) (f : Y) :
    entry p q ((∏ i, probe Y A (x i)) * C f) = select p x * coeff (tag q) f := by
  by_cases hb : ∀ i, x i < A
  · have he (i) : probe Y A (x i) = X (x i) := if_pos (hb i)
    simp only [he, mark_mono, entry_apply, select, hb, true_and]
    rw [mul_comm, coeff_C_mul, coeff_monomial]
    by_cases ht : mark x = tag p <;> simp [ht]
  · obtain ⟨i, hi⟩ := not_forall.mp hb
    have he : ∏ i, probe Y A (x i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    simp [he, select, hb]

theorem select_size (p : Label a A d) (x : Exp a) (h : select p x ≠ 0) :
    size x = root 2 a + (d : ℤ) := by
  unfold select at h
  split at h
  · next hx => exact (mark_size hx.2).trans (center_size p)
  · contradiction

end FQHEResearch.Laughlin.Boson
