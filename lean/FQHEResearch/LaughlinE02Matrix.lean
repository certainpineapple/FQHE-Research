import FQHEResearch.LaughlinE02Orbit
import FQHEResearch.LaughlinE02Read

/-! Localizing the polarized determinant to a single physical block. -/

open MvPolynomial Matrix Equiv
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A B : ℕ} {d : ℤ}

def southTest (N : ℕ) (q : Label a A d) (y : Exp b) :=
  coeff (tag q) (∏ j, dual N A (y j))

def northMatrix (a A : ℕ) (d : ℤ) : Matrix (Label a A d) (Orb 2 a A d) ℂ :=
  Matrix.of fun p x => select p x.val

def southMatrix (N a A b B : ℕ) (d : ℤ) : Matrix (Orb 2 b B d) (Label a A d) ℂ :=
  Matrix.of fun y q => southTest N q y.val

theorem entry_physical (p q : Label a A d) (e : Layout N a b) (σ τ : Perm (Fin N)) :
    entry p q (term e (U N A) (V N A) σ τ) =
      select p (localA e σ τ) * southTest N q (localB e σ τ) := by
  unfold term
  simp_rw [V_entry]
  rw [← map_prod]
  exact entry_separated p q (localA e σ τ) (∏ j, dual N A (localB e σ τ j))

theorem match_pair (e : Layout N a b) (σ τ : Perm (Fin N))
    (x : Orb 2 a A d) (y : Orb 2 b B d) (hB : B ≤ flux 2 N+1) :
    pair σ τ = join e x.val (flip (flux 2 N) y.val) ↔
      localA e σ τ = x.val ∧ localB e σ τ = y.val := by
  constructor
  · intro h
    rw [localA, localB, h, north_join, south_join]
    refine ⟨rfl, ?_⟩
    funext j
    have := y.property.1 j
    exact Nat.sub_sub_self (by omega)
  · rintro ⟨hx,hy⟩
    rw [← hx, ← hy, pair_join]

theorem supported_pair (hB : N ≤ B) (p q : Label a A d) (e : Layout N a b)
    (σ τ : Perm (Fin N))
    (h : select p (localA e σ τ) * southTest N q (localB e σ τ) ≠ 0) :
    (∃ x : Orb 2 a A d, localA e σ τ = x.val) ∧
    (∃ y : Orb 2 b B d, localB e σ τ = y.val) := by
  have hs := left_ne_zero_of_mul h
  have hx := select_size p _ hs
  have hb : ∀ i, localA e σ τ i < A := by
    unfold select at hs
    split at hs
    · next he => exact he.1
    · contradiction
  refine ⟨⟨⟨_, hb, hx⟩, rfl⟩, ⟨⟨localB e σ τ, ?_, ?_⟩, rfl⟩⟩
  · intro j
    by_contra hn
    have hN := layout_size e
    have := j.isLt
    have hd : dual N A (localB e σ τ j) = 0 := if_neg (by omega)
    have hz : ∏ k, dual N A (localB e σ τ k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hd
    exact right_ne_zero_of_mul h (by rw [southTest, hz, coeff_zero])
  · change size (localB e σ τ) = _
    have := pair_offset e σ τ
    omega

end FQHEResearch.Laughlin.Boson
