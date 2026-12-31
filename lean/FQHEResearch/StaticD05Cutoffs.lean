import FQHEResearch.StaticD05Three
import FQHEResearch.StaticD05Decay

/-! The three statements of (D.25) with the original degree M.
The first two forms vanish on the full labelled relative spaces. -/

namespace FQHEResearch.StaticD05
open StaticD03.Plane Filter
noncomputable section

theorem four_exponential {p : ℕ} (hp : p = 1 ∨ p = 2) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ᶠ M : ℕ in atTop, Four.normBlock p M ≤ K * Real.exp (-c*M) := by
  refine ⟨-Real.log (7/8),Four.envelope (Four.buffer p),?_,Four.envelope_pos _,?_⟩
  · exact neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  · filter_upwards [Four.norm_bound hp] with M h
    rw [neg_neg,mul_comm (Real.log _),Real.exp_nat_mul,Real.exp_log (by norm_num)]
    exact h

theorem cutoffs {p : ℕ} (hp : 1 ≤ p) :
    (∀ M, p-1 ≤ M → ∀ x : P 2, Relative 2 M x → onePair 0 1 p M x = 0) ∧
    (∀ M, 3*p+8 ≤ M → ∀ x : P 3, Relative 3 M x → connectedThree p M x = 0) ∧
    (p = 1 ∨ p = 2 → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ᶠ M : ℕ in atTop, Four.normBlock p M ≤ K * Real.exp (-c*M)) :=
  ⟨fun _ h _ => connected_two_zero hp h,fun _ h _ => connected_three_zero h,four_exponential⟩

def diameter {V : Type*} (S : Set V) (q : V → ℝ) := sSup (q '' S) - sInf (q '' S)

theorem zero_diameter {V : Type*} (S : Set V) (q : V → ℝ)
    (h : ∀ x ∈ S, q x = 0) : diameter S q = 0 := by
  unfold diameter
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he,Real.sSup_empty,Real.sInf_empty]
  have he : q '' S = {0} := by
    ext r
    constructor
    · rintro ⟨v,hv,rfl⟩; exact h v hv
    · rintro (rfl : r = 0); exact ⟨x,hx,h x hx⟩
  rw [he,csSup_singleton,csInf_singleton,sub_self]

theorem lower_widths {p : ℕ} (hp : 1 ≤ p) (A : ℕ → Set (P 2)) (B : ℕ → Set (P 3))
    (ha : ∀ M, ∀ x ∈ A M, Relative 2 M x) (hb : ∀ M, ∀ x ∈ B M, Relative 3 M x) :
    (∀ᶠ M in atTop, diameter (A M) (onePair 0 1 p M) = 0) ∧
    (∀ᶠ M in atTop, diameter (B M) (connectedThree p M) = 0) ∧
    (p = 1 ∨ p = 2 → Tendsto (Four.width p) atTop (nhds 0)) := by
  refine ⟨?_,?_,Four.width_tendsto_zero⟩
  · filter_upwards [eventually_ge_atTop (p-1)] with M hM
    exact zero_diameter _ _ fun x hx => connected_two_zero hp hM (ha M x hx)
  · filter_upwards [eventually_ge_atTop (3*p+8)] with M hM
    exact zero_diameter _ _ fun x hx => connected_three_zero hM (hb M x hx)

end
end FQHEResearch.StaticD05
