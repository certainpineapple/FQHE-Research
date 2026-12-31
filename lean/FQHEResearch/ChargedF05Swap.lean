import FQHEResearch.ChargedF05ExteriorWeight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The two changes to exterior exponents in a power-sum coefficient.
The number below the window edge decreases, or the weight increases. -/

open Function
namespace FQHEResearch.OrbitalWindow

variable {ℓ q S : ℕ}

def low (ℓ : ℕ) (d : Fin q → ℕ) := ∑ i, if d i < ℓ then 1 else 0

def score (ℓ : ℕ) (d : Fin q → ℕ) := ∑ i, weight ℓ (d i)

theorem low_bound {d : Fin q → ℕ} (hd : Injective d) : low ℓ d ≤ ℓ := by
  let s := Finset.univ.filter (fun i => d i < ℓ)
  have h : s.image d ⊆ Finset.range ℓ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hh := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ hd,Finset.card_range] at hh
  unfold low
  rw [← Finset.sum_filter]
  simpa [s] using hh

theorem score_bound {t : ℕ} {d : Fin q → ℕ} (hd : ∀ i, d i ≤ t) :
    score ℓ d ≤ q * (t^2 + 2*correction ℓ ℓ) := by
  simpa [score] using Finset.sum_le_sum
    (s:=Finset.univ) (fun i _ => weight_bound (ℓ:=ℓ) (hd i))

private theorem update_sum (f : ℕ → ℕ) (d : Fin q → ℕ) (i : Fin q) (j : ℕ) :
    (∑ a, f (update d i j a)) + f (d i) = (∑ a, f (d a)) + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),update_self,
    ← Finset.add_sum_erase _ (fun a => f (d a)) (Finset.mem_univ i)]
  have he : (∑ a ∈ Finset.univ.erase i, f (update d i j a)) =
      ∑ a ∈ Finset.univ.erase i, f (d a) :=
    Finset.sum_congr rfl fun a ha => by rw [update_of_ne (Finset.mem_erase.mp ha).1]
  rw [he]
  omega

theorem low_raise (d : Fin q → ℕ) (i : Fin q) (hi : d i < ℓ) (hs : ℓ ≤ S) :
    low ℓ (update d i (S+d i)) + 1 = low ℓ d := by
  have h := update_sum (fun x => if x < ℓ then 1 else 0) d i (S+d i)
  simpa only [if_pos hi,if_neg (show ¬S+d i < ℓ by omega),add_zero,low] using h

theorem swap_progress (d : Fin q → ℕ) (i j : Fin q) (hi : d i < ℓ)
    (hne : j ≠ i) (hj : S ≤ d j) (hole : d j ≠ S + d i)
    (h₁ : start ℓ (d i) < S) (h₂ : S < start ℓ (d i+1)) :
    let d' := update (update d i (S+d i)) j (d j - S)
    low ℓ d' < low ℓ d ∨ low ℓ d' = low ℓ d ∧ score ℓ d < score ℓ d' := by
  have hs : ℓ ≤ S := le_trans ((start_mono ℓ).monotone (Nat.zero_le (d i))) h₁.le
  let D := update d i (S+d i)
  have hr := low_raise d i hi hs
  have hl := update_sum (fun x => if x < ℓ then 1 else 0) D j (d j-S)
  rw [show D j = d j from update_of_ne hne _ _,if_neg (show ¬d j < ℓ by omega)] at hl
  unfold D at hl
  unfold low at *
  by_cases hx : d j-S < ℓ
  · rw [if_pos hx] at hl
    right
    constructor
    · omega
    have hw := weight_lt hi hx (by omega) h₁ h₂
    rw [Nat.add_sub_of_le hj] at hw
    have hu := update_sum (weight ℓ) d i (S+d i)
    have hv := update_sum (weight ℓ) D j (d j-S)
    rw [show D j = d j from update_of_ne hne _ _] at hv
    unfold D at hv
    unfold score
    omega
  · rw [if_neg hx] at hl
    left
    omega

end FQHEResearch.OrbitalWindow
