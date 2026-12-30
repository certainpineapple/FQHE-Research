import FQHEResearch.LaughlinE02Physical
import FQHEResearch.LaughlinE02Top

/-! A Gram expansion from the two permutation sums. The shared feature
indices record the contracted columns and the unchanged south labels. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A B : ℕ} {d : ℤ}

abbrev Feature (N a b : ℕ) := (Fin a → Fin N) × (Fin b → Fin N)

def fixed (e : Layout N a b) (σ : Perm (Fin N)) : Fin b → Fin N :=
  fun i => σ (right e i)

def component (e : Layout N a b) (p : Label a A d) (k : Fin a → Fin N)
    (z : Fin b → Fin N) (σ : Perm (Fin N)) : ℂ :=
  if fixed e σ = z then parity σ * select p (positions e σ k) else 0

def features (e : Layout N a b) (A : ℕ) (d : ℤ) :
    Matrix (Label a A d) (Feature N a b) ℂ :=
  Matrix.of fun p w => ∑ σ : Perm (Fin N), component e p w.1 w.2 σ

theorem component_real (e : Layout N a b) (p : Label a A d)
    (k : Fin a → Fin N) (z : Fin b → Fin N) (σ : Perm (Fin N)) :
    star (component e p k z σ) = component e p k z σ := by
  unfold component parity select
  split_ifs <;> simp

theorem fixed_test (e : Layout N a b) (σ τ : Perm (Fin N)) :
    (∏ j, (1 : Sq N XY) (σ (right e j)) (τ (right e j))) =
      if fixed e σ = fixed e τ then 1 else 0 := by
  split
  · next h =>
    apply Finset.prod_eq_one
    intro j _
    rw [show σ (right e j) = τ (right e j) from congrFun h j, one_apply_eq]
  · next h =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (one_apply_ne hj)

theorem changed_entry (hA : A ≤ N-1) (p q : Label a A d) (e : Layout N a b)
    (σ τ : Perm (Fin N)) :
    entry p q (eps XY σ * eps XY τ * term e (U N A * T N A) 1 σ τ) =
      ∑ k : Fin a → Fin N, ∑ z : Fin b → Fin N,
        component e p k z σ * component e q k z τ := by
  rw [entry_signed, term, fixed_test]
  simp only [mul_apply, Fintype.prod_sum]
  split
  · next h =>
    rw [mul_one, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [changed_factor hA, Finset.sum_eq_single (fixed e τ)]
    · simp only [component, h, if_true]
      ring
    · intro z _ hz; simp [component, Ne.symm hz]
    · simp
  · next h =>
    rw [mul_zero, map_zero, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro z _
    unfold component
    split_ifs with h₁ h₂ <;> first | exact (h (h₁.trans h₂.symm)).elim | simp

def gram (e : Layout N a b) (A : ℕ) (d : ℤ) :=
  features e A d * (features e A d)ᴴ

theorem gram_entry (hA : A ≤ N-1) (e : Layout N a b) (p q : Label a A d) :
    gram e A d p q = entry p q (mixed e (U N A * T N A) 1) := by
  rw [mixed, map_sum]
  simp only [map_sum, changed_entry hA, gram, mul_apply, conjTranspose_apply,
    features, of_apply, star_sum, component_real, Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, sum_pairs, Finset.sum_comm]

theorem gram_factor (e : Layout N a b) (hA : A ≤ N-1)
    (hB : N ≤ B) (hc : B ≤ flux 2 N + 1) (d : ℤ) :
    gram e A d = parity (Fin.revPerm (n := N)) •
      (northMatrix a A d * block e 2 A B d * southMatrix N a A b B d) := by
  ext p q
  rw [gram_entry hA, mixed_change, mul_comm _ (C _), entry_scalar, smul_apply,
    physical_product e hB hc, smul_eq_mul]

end FQHEResearch.Laughlin.Boson
