import FQHEResearch.ChargedF05Weight
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exterior gap positions and the integer score used by the
fixed-window restoration. Kept separate from the Jacobi density module. -/
namespace FQHEResearch.OrbitalWindow

def start (ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ
  | a+1 => start ℓ a + 8*(start ℓ a+1+a+2)+1

theorem start_mono (ℓ : ℕ) : StrictMono (start ℓ) := by
  apply strictMono_nat_of_lt_succ
  intro a
  rw [start]
  omega

def correction (ℓ : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => correction ℓ a + start ℓ (a+1)

private theorem correction_mono (ℓ : ℕ) : Monotone (correction ℓ) := by
  apply monotone_nat_of_le_succ
  intro a
  rw [correction]
  omega

def weight (ℓ t : ℕ) :=
  if t < ℓ then t^2 + 2*correction ℓ t else t^2

theorem weight_bound {ℓ t d : ℕ} (h : d ≤ t) :
    weight ℓ d ≤ t^2 + 2*correction ℓ ℓ := by
  unfold weight
  split_ifs with hd
  · exact Nat.add_le_add (Nat.pow_le_pow_left h 2)
      (Nat.mul_le_mul_left 2 ((correction_mono ℓ) hd.le))
  · exact (Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _)

private theorem chain_lt (g : ℕ → ℤ) (a b : ℕ) (hab : a < b)
    (h : ∀ t, a ≤ t → t < b → g t < g (t+1)) : g a < g b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : a = b
    · subst b
      exact h a le_rfl (Nat.lt_succ_self a)
    · have h' : a < b := by omega
      exact (ih h' (fun t ht hb => h t ht (by omega))).trans
        (h b h'.le (Nat.lt_succ_self b))

/-- For fixed S, moving the uniquely preferred low exponent a upward
and returning another low exponent b strictly increases the score. -/
theorem weight_lt {ℓ a b S : ℕ} (ha : a < ℓ) (hb : b < ℓ)
    (hne : b ≠ a) (h₁ : start ℓ a < S) (h₂ : S < start ℓ (a+1)) :
    weight ℓ a + weight ℓ (S+b) < weight ℓ (S+a) + weight ℓ b := by
  have hS : ℓ ≤ S :=
    le_trans ((start_mono ℓ).monotone (Nat.zero_le a)) h₁.le
  let g (t : ℕ) : ℤ := (S:ℤ)^2 + 2*(S:ℤ)*(t:ℤ) - 2*(correction ℓ t : ℤ)
  have hg (t : ℕ) (ht : t < ℓ) :
      (weight ℓ (S+t) : ℤ) - (weight ℓ t : ℤ) = g t := by
    rw [weight,if_neg (by omega),weight,if_pos ht]
    simp only [g,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hstep (t : ℕ) : g (t+1) - g t =
      2*((S:ℤ) - (start ℓ (t+1):ℤ)) := by
    simp only [g,correction,Nat.cast_add,Nat.cast_one]
    ring
  have hgain : g b < g a := by
    rcases lt_or_gt_of_ne hne with hba|hab
    · apply chain_lt g b a hba
      intro t _ ht
      have hs : start ℓ (t+1) < S :=
        lt_of_le_of_lt ((start_mono ℓ).monotone (by omega)) h₁
      have hz : (start ℓ (t+1):ℤ) < (S:ℤ) := by exact_mod_cast hs
      linarith [hstep t]
    · have hneg : -g a < -g b := by
        apply chain_lt (fun t => -g t) a b hab
        intro t ht _
        have hs : S < start ℓ (t+1) :=
          h₂.trans_le ((start_mono ℓ).monotone (by omega))
        have hz : (S:ℤ) < (start ℓ (t+1):ℤ) := by exact_mod_cast hs
        linarith [hstep t]
      linarith
  have he : (weight ℓ a : ℤ) + (weight ℓ (S+b) : ℤ) <
      (weight ℓ (S+a) : ℤ) + (weight ℓ b : ℤ) := by
    linarith [hg a ha,hg b hb]
  exact_mod_cast he

end FQHEResearch.OrbitalWindow
