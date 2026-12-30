import FQHEResearch.ChargedB03SixPower

/-! B.20. The triangular change of basis is valid for arbitrary
six-particle polynomials satisfying the prefix orders, including
complex coefficients and the bosonic boundary p=1. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta

variable {F : P 5} {m : ℕ}

noncomputable def read (m : ℕ) (F : P 5) (a b : ℕ) := coeff (lab m a b) F

theorem ordered_step (hf : Ordered m 1 F) :
    let f := read m F
    let g := read (m+1) (Delta 5 * F)
    g 0 0 = f 0 0 ∧ g 0 1 = f 0 1 - f 0 0 ∧ g 1 0 = f 1 0 - f 0 0 ∧
      g 1 1 = f 1 1 - f 1 0 - f 0 1 + f 0 0 := by
  dsimp only [read]
  have h0 : 0 ≤ (1:ℕ) := Nat.zero_le _
  have h1 : 1 ≤ (1:ℕ) := le_rfl
  rw [coeff_next hf h0 h0,coeff_next hf h0 h1,coeff_next hf h1 h0,coeff_next hf h1 h1]
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ]
  all_goals repeat' first | apply And.intro | ring1

theorem transfer (hf : Ordered 0 1 F) (m : ℕ) :
    let f := read 0 F
    let g := read m (Delta 5 ^ m * F)
    Ordered m 1 (Delta 5 ^ m * F) ∧
    g 0 0 = f 0 0 ∧ g 0 1 = f 0 1 - m * f 0 0 ∧ g 1 0 = f 1 0 - m * f 0 0 ∧
      g 1 1 = f 1 1 - m * f 1 0 - m * f 0 1 + (m:ℂ)^2 * f 0 0 := by
  induction m with
  | zero => simp [hf]
  | succ m ih =>
    obtain ⟨h,h0,h1,h2,h3⟩ := ih
    obtain ⟨g0,g1,g2,g3⟩ := ordered_step h
    rw [pow_succ',mul_assoc]
    refine ⟨ordered_next h,?_,?_,?_,?_⟩ <;>
      simp only [g0,g1,g2,g3,h0,h1,h2,h3,Nat.cast_succ] <;> ring

end FQHEResearch.SingleHole.Six
