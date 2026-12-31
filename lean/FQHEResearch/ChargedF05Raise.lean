import FQHEResearch.ChargedF05Spacing
import FQHEResearch.ChargedF05Power
import FQHEResearch.ChargedF05Swap

/-! Isolate one low orbital in a power-sum column. The shift chosen
in the gap provided by U.13 cannot collide with any exterior orbital. -/

open MvPolynomial Function
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalRows

variable {n q m ℓ p : ℕ} {e : Layout (n+1) m q} {f : P n} {d : Fin q → ℕ}

theorem choose_shift (hp : 2 ≤ p) (hf : f ∈ U n p) (h : column ℓ e d f ≠ 0)
    (i : Fin q) (hi : d i < ℓ) :
    ∃ S, ℓ ≤ S ∧ S ≤ start ℓ ℓ ∧ start ℓ (d i) < S ∧ S < start ℓ (d i+1) ∧
      ∀ j, d j ≠ S+d i := by
  obtain ⟨x,hx⟩ := column_ne e d h
  obtain ⟨S,h₁,h₂,h₃⟩ := missing_shift hp hf hx (start ℓ (d i)) (d i)
  have h₄ : S < start ℓ (d i+1) := by rw [start]; omega
  have hs : ℓ ≤ S := le_trans ((start_mono ℓ).monotone (Nat.zero_le (d i))) h₁.le
  refine ⟨S,hs,h₄.le.trans ((start_mono ℓ).monotone hi),h₁,h₄,?_⟩
  intro j
  simpa only [join_out] using h₃ (e.symm (.inl j))

theorem isolate_column (A : Submodule ℂ (State ℓ m)) (i : Fin q) (hi : d i < ℓ)
    {S : ℕ} (hs : ℓ ≤ S) (h₁ : start ℓ (d i) < S) (h₂ : S < start ℓ (d i+1))
    (hole : ∀ j, d j ≠ S+d i) (hraised : column ℓ e (update d i (S+d i)) (raised S f) ∈ A)
    (hbetter : ∀ d', low ℓ d' < low ℓ d ∨
      low ℓ d' = low ℓ d ∧ score ℓ d < score ℓ d' → column ℓ e d' f ∈ A) :
    column ℓ e d f ∈ A := by
  let D := update d i (S+d i)
  let g (j : Fin q) := if S ≤ D j then column ℓ e (update D j (D j-S)) f else 0
  have hsum : ∑ j, g j ∈ A := by rw [column_raised e _ _ hs] at hraised; exact hraised
  have he : g i = column ℓ e d f := by simp [g,D]
  have hrest : ∑ j ∈ Finset.univ.erase i, g j ∈ A := by
    apply A.sum_mem
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    unfold g
    rw [show D j = d j from update_of_ne hji _ _]
    split
    · exact hbetter _ (swap_progress d i j hi hji (by assumption) (hole j) h₁ h₂)
    · exact A.zero_mem
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),he] at hsum
  simpa only [add_sub_cancel_right] using A.sub_mem hsum hrest

end FQHEResearch.OrbitalWindow
