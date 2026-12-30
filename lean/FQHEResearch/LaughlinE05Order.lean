import FQHEResearch.LaughlinE05Series

/-! Minimum generation order in the symmetric-function presentation. -/

namespace FQHEResearch.LaughlinE05
noncomputable section

variable (K : Type) [Field K] [CharZero K]

/-- For a family of complete-function series H, test generation by
exterior consequences and truncation in every sector above p. -/
def GeneratedThrough {A : ℕ → Type} [∀ a, CommRing (A a)]
    (h g : ∀ a, ℕ → A a) (r ℓ p : ℕ) : Prop :=
  ∀ a, 2 ≤ a → a ≤ ℓ → p < a →
    tail (g a) (firstIndex r ℓ a) ≤ lower (h a) (g a) r ℓ a

def rows (K : Type) [CommRing K] (r a : ℕ) : ℕ → MvPolynomial (Fin a) K :=
  row MvPolynomial.X r

variable {r ℓ p : ℕ}

/-- The lower bound holds even allowing arbitrary multipliers. -/
theorem order_le_generated (hr : 2 ≤ r) (hl : 2 ≤ ℓ)
    (hp : GeneratedThrough (rows K 1) (rows K r) r ℓ p) :
    order r ℓ ≤ p := by
  have h := separates_order hr hl
  by_contra! hlt
  exact axis_separates K hr h (hp _ h.1 h.2.1 hlt)

/-- The upper bound only needs the constant terms of the series.
In particular the multipliers used here are symmetric. -/
theorem generated_of_order_le {A : ℕ → Type} [∀ a, CommRing (A a)]
    [∀ a, Algebra ℚ (A a)] {h g : ∀ a, ℕ → A a}
    (hh : ∀ a, h a 0 = 1) (hg : ∀ a, g a 0 = 1)
    (hr : 2 ≤ r) (hl : 2 ≤ ℓ) (hp : order r ℓ ≤ p) :
    GeneratedThrough h g r ℓ p := by
  intro a _ _ ha
  exact above_order (hh a) (hg a) hr hl (hp.trans_lt ha)

/-- Exact minimum in the ideals (g_j), (h_d) + (F_{k,p}) of Appendix G. -/
theorem generation_order (hr : 2 ≤ r) (hl : 2 ≤ ℓ) :
    GeneratedThrough (rows K 1) (rows K r) r ℓ p ↔ order r ℓ ≤ p := by
  refine ⟨order_le_generated K hr hl, ?_⟩
  exact generated_of_order_le (fun _ => row_zero _ _) (fun _ => row_zero _ _) hr hl

theorem generation_order_large (hr : 2 ≤ r) (hl : 2 ≤ ℓ) (hw : r*(r-1) ≤ ℓ) :
    GeneratedThrough (rows K 1) (rows K r) r ℓ p ↔ r ≤ p := by
  rw [generation_order K hr hl, order_large hr hl hw]

end
end FQHEResearch.LaughlinE05
