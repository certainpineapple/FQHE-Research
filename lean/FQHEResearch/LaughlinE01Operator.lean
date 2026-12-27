import FQHEResearch.LaughlinE01Triangle
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! A triangular Euler operator with a finite exchange correction. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {s : ℕ}

def euler (i : Fin s) (f : P s) := X i * pderiv i f

theorem euler_mono (i : Fin s) (q : Exp s) :
    euler i (mono q) = (q i : ℂ) • mono q := by
  rw [euler, mono, X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul]
  rfl

theorem euler_mul (i : Fin s) (p q : P s) :
    euler i (p*q) = euler i p * q + p * euler i q := by
  rw [euler, euler, euler, pderiv_mul]; ring

def others (i : Fin s) := Finset.univ.erase i

@[simp] theorem mem_others (i j : Fin s) : j ∈ others i ↔ j ≠ i := by simp [others]

theorem others_card (i : Fin s) : (others i).card = s-1 := by
  simp [others, Finset.card_erase_of_mem]

def op (w : Perm (Fin s)) (r : ℕ) (i : Fin s) : P s →ₗ[ℂ] P s where
  toFun f := euler i f + (r : ℂ) • ∑ j ∈ others i, pairOp w i j f
  map_add' f g := by
    have ha (j : Fin s) : pairOp w i j (f+g) = pairOp w i j f + pairOp w i j g := by
      unfold pairOp
      split <;> rw [exchange_add]
      abel
    simp only [euler, map_add, mul_add, ha, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' c f := by
    have hs (j : Fin s) : pairOp w i j (c • f) = c • pairOp w i j f := by
      unfold pairOp
      split <;> rw [exchange_smul]
      simp [smul_sub]
    simp only [euler, map_smul, Derivation.map_smul, mul_smul_comm, hs, ← Finset.smul_sum,
      RingHom.id_apply, smul_add]
    rw [smul_comm (r : ℂ) c]

def diag (w : Perm (Fin s)) (r : ℕ) (i : Fin s) (q : Exp s) :=
  q i + r * ∑ j ∈ others i, pairDiag w i j q

theorem op_lower (w : Perm (Fin s)) (r : ℕ) (i : Fin s) (q : Exp s)
    (V : Submodule ℂ (P s)) (hV : ∀ p, Earlier w q p → mono p ∈ V) :
    op w r i (mono q) - (diag w r i q : ℂ) • mono q ∈ V := by
  change euler i (mono q) + _ - _ ∈ V
  rw [euler_mono, diag, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_smul, mul_smul,
    Finset.sum_smul, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  apply V.smul_mem
  apply V.sum_mem
  intro j hj
  exact pair_lower w q ((mem_others i j).mp hj).symm V hV

theorem diag_max (w : Perm (Fin s)) (r : ℕ) (i : Fin s) (q : Exp s)
    (hi : ∀ j, q j ≤ q i) (ht : ∀ j, q j = q i → w j ≤ w i) :
    diag w r i q = q i + r * (s-1) := by
  have h (j : Fin s) (hj : j ∈ others i) : pairDiag w i j q = 1 := by
    apply if_pos
    rcases (hi j).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, lt_of_le_of_ne (ht j h) (w.injective.ne ((mem_others i j).mp hj))⟩
  rw [diag, Finset.sum_congr rfl h, Finset.sum_const, others_card, smul_eq_mul, mul_one]

end FQHEResearch.Laughlin
