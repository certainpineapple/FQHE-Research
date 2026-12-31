import FQHEResearch.PairedH03Bounds
import FQHEResearch.PairedH03Series
import Mathlib.Data.Int.Interval

/-! (V.3), with the integer d denoting twice the neutral charge. -/
noncomputable section
namespace FQHEResearch.PairedH03
open PowerSeries Finset

def lattice (paired : Bool) (m : ℕ) (d : ℤ) : Prop :=
  if paired then (d+m)%4 = 0 else (d+m)%2 = 0

instance (b : Bool) (m : ℕ) (d : ℤ) : Decidable (lattice b m d) := by
  unfold lattice
  infer_instance

def charges (b : Bool) (m j : ℕ) : Finset ℤ :=
  (Icc (-(cutoff j : ℤ)) (cutoff j)).filter fun d => lattice b m d ∧ neutral d ≤ j

@[simp] theorem mem_charges {b : Bool} {m j : ℕ} {d : ℤ} :
    d ∈ charges b m j ↔ lattice b m d ∧ neutral d ≤ j := by
  rw [charges, mem_filter, mem_Icc]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have := neutral_small h.2
  omega

def sector (d : ℤ) (j : ℕ) := coeff ℕ j (X^(neutral d) * unrestricted^2)

/-- The coefficient [x^j] of Jₘ (false) or Pₘ (true). -/
def count (b : Bool) (m j : ℕ) := ∑ d ∈ charges b m j, sector d j

theorem regular_parity {m j : ℕ} (hm : m%2 = 0) :
    count false m j = 2 * count true m j := by
  let p (d : ℤ) := (d + m)%4 = 0
  let S := charges false m j
  have he : S.filter p = charges true m j := by
    ext d
    simp only [S,p,mem_filter,mem_charges,lattice,Bool.false_eq_true,↓reduceIte]
    omega
  have ho : (∑ d ∈ S.filter (fun d => ¬p d), sector d j) = count true m j := by
    unfold count
    refine sum_bij' (fun d _ => 2-d) (fun d _ => 2-d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      obtain ⟨h₃,h₄⟩ := mem_charges.mp h₁
      change (d+(m:ℤ))%2 = 0 at h₃
      change ¬(d+(m:ℤ))%4 = 0 at h₂
      rw [mem_charges,neutral_reflect]
      exact ⟨show (2-d+(m:ℤ))%4 = 0 by omega,h₄⟩
    · intro d hd
      obtain ⟨h₁,h₂⟩ := mem_charges.mp hd
      change (d+(m:ℤ))%4 = 0 at h₁
      apply mem_filter.mpr
      refine ⟨mem_charges.mpr ⟨?_,by rwa [neutral_reflect]⟩,?_⟩
      · exact show (2-d+(m:ℤ))%2 = 0 by omega
      · exact show ¬(2-d+(m:ℤ))%4 = 0 by omega
    · intros; dsimp only; omega
    · intros; dsimp only; omega
    · intro d _
      rw [sector,sector,neutral_reflect]
  change (∑ d ∈ S, sector d j) = _
  rw [← sum_filter_add_sum_filter_not S p, he, ho, two_mul]
  rfl

/-- Three halves at the coexistence point, as an exact integer identity. -/
theorem even_enhancement {m : ℕ} (hm : m%2 = 0) (j : ℕ) :
    2*(count false m j + count true m j) = 3*count false m j := by
  rw [regular_parity hm]
  omega

end FQHEResearch.PairedH03
