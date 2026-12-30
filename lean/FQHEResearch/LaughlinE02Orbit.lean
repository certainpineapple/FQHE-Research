import FQHEResearch.LaughlinE02Mixed

/-! The ordered double determinant for Δ², before grouping occupations. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b : ℕ}

def pair (σ τ : Perm (Fin N)) : Exp N := fun i => (σ i).val + (τ i).val

theorem delta_two (q : Exp N) :
    coeff (idx q) (Δ N ^ 2) = ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N),
      if pair σ τ = q then parity σ * parity τ else 0 := by
  have h : Δ N = ∑ σ : Perm (Fin N), C (parity σ) * mono (fun i => (σ i).val) := by
    rw [Δ, chargedVandermonde_perm_expansion]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mono, monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_one, one_mul]
    rfl
  rw [pow_two, h, Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [mul_mul_mul_comm, ← map_mul, mono_mul, coeff_C_mul, mono, coeff_monomial]
  change _ * (if idx (pair σ τ) = idx q then _ else _) = _
  simp [idx]

theorem pair_bound (σ τ : Perm (Fin N)) (i : Fin N) : pair σ τ i ≤ flux 2 N := by
  unfold pair flux
  omega

theorem pair_size (σ τ : Perm (Fin N)) : size (pair σ τ) = root 2 N := by
  have e (π : Perm (Fin N)) : ∑ i, ((π i).val : ℤ) = N.choose 2 := by
    rw [Equiv.sum_comp π (fun j => (j.val : ℤ)), ← Nat.cast_sum, sum_indices]
  simp only [size, pair, Nat.cast_add, Finset.sum_add_distrib, e, root, Nat.cast_mul,
    Nat.cast_ofNat, two_mul]

def localA (e : Layout N a b) (σ τ : Perm (Fin N)) := north e (pair σ τ)

def localB (e : Layout N a b) (σ τ : Perm (Fin N)) :=
  flip (flux 2 N) (south e (pair σ τ))

theorem pair_join (e : Layout N a b) (σ τ : Perm (Fin N)) :
    join e (localA e σ τ) (flip (flux 2 N) (localB e σ τ)) = pair σ τ := by
  have h : flip (flux 2 N) (localB e σ τ) = south e (pair σ τ) := by
    funext j
    exact Nat.sub_sub_self (pair_bound _ _ _)
  rw [h, localA, join_parts]

theorem pair_offset (e : Layout N a b) (σ τ : Perm (Fin N)) :
    size (localB e σ τ) - root 2 b = size (localA e σ τ) - root 2 a := by
  have htot : size (pair σ τ) = size (localA e σ τ) + size (south e (pair σ τ)) := by
    unfold size
    rw [← Equiv.sum_comp e.symm (fun i => ((pair σ τ i) : ℤ)), Fintype.sum_sum_type]
    rfl
  have hB : size (localB e σ τ) = (b : ℤ) * flux 2 N - size (south e (pair σ τ)) := by
    have he (j : Fin b) : (localB e σ τ j : ℤ) =
        (flux 2 N : ℤ) - south e (pair σ τ) j := Nat.cast_sub (pair_bound _ _ _)
    simp only [size, he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hroot (s : ℕ) : (root 2 s : ℤ) = (s : ℤ)*(s-1) := by
    rw [root, double_choose]
    cases s with
    | zero => simp
    | succ s => rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hn : (N : ℤ) = a+b := by exact_mod_cast layout_size e
  rw [pair_size, hroot] at htot
  rw [hB, hroot, hroot]
  by_cases h : N = 0
  · have hb : (b : ℤ) = 0 := by omega
    have ha : (a : ℤ) = 0 := by omega
    have hz : (N : ℤ) = 0 := by omega
    simp only [hb, ha, zero_mul]
    rw [hz, zero_mul] at htot
    omega
  rw [flux, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_ofNat]
  rw [hn] at htot ⊢
  linear_combination htot

end FQHEResearch.Laughlin.Boson
