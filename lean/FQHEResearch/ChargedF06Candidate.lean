import FQHEResearch.JainA06Grade
import FQHEResearch.JainA06PairChannels

/-! Paper IV, P.24. Sum over labelled permutations of the two
Vandermonde blocks. Each choice of the two-element block has the same
positive multiplicity. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02PhysicalDelta JainA06 JainA08Occupation

noncomputable section

def seed (l : ℕ) : P (l+2) :=
  rename (Fin.castAdd 2) (Delta l ^ 2) *
    rename (Fin.natAdd (l+1)) (Delta 1 ^ (2*l))

def symSeed (l : ℕ) : P (l+2) :=
  ∑ σ : Equiv.Perm (Fin (l+3)), rename σ (seed l)

def omega (l p : ℕ) : P (l+2) := Delta (l+2)^(p-1) * symSeed l

theorem symSeed_rename (l : ℕ) (τ : Equiv.Perm (Fin (l+3))) :
    rename τ (symSeed l) = symSeed l := by
  unfold symSeed
  rw [map_sum]
  simp only [rename_rename]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => rename σ (seed l))

theorem omega_statistics (l p : ℕ) : Statistics p (omega l p) := by
  have hd : Statistics p (Delta (l+2)^(p-1)) := by
    intro σ
    let s : P (l+2) := ((Equiv.Perm.sign σ : ℤ) : P (l+2))
    have hs : s^2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t <;> simp [s,t]
    have he (m : ℕ) : s^m = s^(m%2) := by
      conv_lhs => rw [← Nat.mod_add_div m 2]
      rw [pow_add,pow_mul,hs,one_pow,mul_one]
    rw [map_pow,Delta_rename,mul_pow]
  intro σ
  unfold omega
  rw [map_mul,symSeed_rename,hd σ]
  ring

end
end FQHEResearch.OrderJump
