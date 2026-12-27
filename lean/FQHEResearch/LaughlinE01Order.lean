import FQHEResearch.LaughlinE01Exchange
import Mathlib.Tactic.Linarith

/-! Ordering the triangular terms, including the tie-breaking permutation. -/

open Equiv
namespace FQHEResearch.Laughlin

variable {s : ℕ} {i j : Fin s}

def size (q : Exp s) := ∑ k, (q k : ℤ)

def score (w : Perm (Fin s)) (q : Exp s) : ℕ :=
  ∑ k, ((s+1) * (q k)^2 + (w k).val * q k)

def Earlier (w : Perm (Fin s)) (q p : Exp s) : Prop :=
  score w p < score w q ∧ size p = size q ∧ ∀ L, (∀ i, q i ≤ L) → ∀ i, p i ≤ L

private theorem two_sites {A : Type} [AddCommMonoid A] (f g : Fin s → A)
    (h : i ≠ j) (he : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∃ c, (∑ k, f k) = c + f j + f i ∧ (∑ k, g k) = c + g j + g i := by
  let T := (Finset.univ.erase i).erase j
  have e (p : Fin s → A) : (∑ k, p k) = (∑ k ∈ T, p k) + p j + p i := by
    rw [Finset.sum_erase_add _ _ (by simp [h.symm] : j ∈ Finset.univ.erase i),
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  refine ⟨_, e f, ?_⟩
  have et : ∑ k ∈ T, f k = ∑ k ∈ T, g k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [T] at hk
    exact he k hk.2 hk.1
  rw [et, ← e g]

private theorem score_pair (a b t u v n : ℕ) (ht : 0 < t) (hle : b+t ≤ a)
    (hv : v < n) (h : b+t < a ∨ v < u) :
    (n+1)*(b+t)^2 + v*(b+t) + ((n+1)*(a-t)^2 + u*(a-t)) <
    (n+1)*b^2 + v*b + ((n+1)*a^2 + u*a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [show b+t+c-t = b+c by omega]
  have e : v*t < u*t + 2*(n+1)*c*t := by
    rcases h with h|h
    · have hs : v < u + 2*(n+1)*c := by
        have hc : 1 ≤ c := by omega
        nlinarith
      simpa [add_mul] using Nat.mul_lt_mul_of_pos_right hs ht
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h ht) (Nat.le_add_right _ _)
  nlinarith

theorem earlier_move (w : Perm (Fin s)) (q : Exp s) (h : i ≠ j)
    (t : ℕ) (ht : 0 < t) (hle : q j+t ≤ q i)
    (hw : q j+t < q i ∨ w j < w i) : Earlier w q (move q i j t) := by
  have he (k : Fin s) (hi : k ≠ i) (hj : k ≠ j) : move q i j t k = q k := by
    simp [move, hi, hj]
  have hi : move q i j t i = q i - t := by simp [move]
  have hj : move q i j t j = q j + t := by simp [move, h.symm]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, h₁, h₂⟩ := two_sites
      (fun k => (s+1)*(move q i j t k)^2 + (w k).val * move q i j t k)
      (fun k => (s+1)*(q k)^2 + (w k).val * q k) h (by
        intro k hk hl; simp only [he k hk hl])
    simp only [hi, hj] at h₁
    rw [score, score, h₁, h₂, add_assoc c, add_assoc c]
    exact Nat.add_lt_add_left (score_pair _ _ _ (w i).val _ _ ht hle (w j).isLt hw) _
  · obtain ⟨c, h₁, h₂⟩ := two_sites (fun k => (move q i j t k : ℤ))
      (fun k => (q k : ℤ)) h (by intro k hk hl; simp only [he k hk hl])
    simp only [hi, hj] at h₁
    rw [size, size, h₁, h₂]
    omega
  · intro L hL k
    have := hL i
    unfold move
    split_ifs <;> first | omega | exact hL k

theorem earlier_swap (w : Perm (Fin s)) (q : Exp s) (hw : w j < w i)
    (h : q j < q i) : Earlier w q (q ∘ swap i j) := by
  rw [← move_end q h.le]
  exact earlier_move w q (fun e => by rw [e] at h; omega) _ (by omega) (by omega) (.inr hw)

end FQHEResearch.Laughlin
