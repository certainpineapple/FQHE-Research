import FQHEResearch.StaticD03Cutoff
import FQHEResearch.StaticD03Cross
import FQHEResearch.StaticD03Polar

/-! The discarded energy in a magnetic decomposition of the pair contacts.
Resolve a channel by spectator occupation and pair momentum, allowing
arbitrarily many outputs (spin, derivative, radial or angular indices)
per channel. -/

namespace FQHEResearch.StaticD03
open Filter
noncomputable section

variable {V W H : Type} [NormedAddCommGroup H] {F a b m : ℕ}

structure Rows (V W H : Type) [NormedAddCommGroup H] (F a b m : ℕ) where
  label : Fin m → Channel
  inside : Fin m → V → H
  outside : Fin m → W → H
  support_in : ∀ k x, inside k x ≠ 0 → ∃ u, (label k).supports F u ∧ core F a b u
  support_out : ∀ k z, outside k z ≠ 0 → ∃ u, (label k).supports F u ∧ ¬ core F a b u

namespace Rows
variable (R : Rows V W H F a b m)

def total (x : V) (z : W) := ∑ k, ‖R.inside k x + R.outside k z‖^2

open Classical in
def internal (x : V) := ∑ k, if retained F a b (R.label k) then ‖R.inside k x‖^2 else 0

open Classical in
def rest (x : V) (z : W) := ∑ k, if retained F a b (R.label k) then ‖R.outside k z‖^2
  else ‖R.inside k x + R.outside k z‖^2

open Classical in
def cross (x : V) := ∑ k, if retained F a b (R.label k) then 0 else ‖R.inside k x‖^2

theorem rest_nonneg (x : V) (z : W) : 0 ≤ R.rest x z := by
  apply Finset.sum_nonneg
  intro k _
  split_ifs <;> exact sq_nonneg _

theorem split (hF : a+b < F) (x : V) (z : W) :
    R.total x z = R.internal x + R.rest x z := by
  unfold total internal rest
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : retained F a b (R.label k)
  · rw [if_pos hk, if_pos hk]
    by_cases hi : R.inside k x = 0
    · simp [hi]
    have ho : R.outside k z = 0 := by
      by_contra hn
      obtain ⟨u, hu, hcu⟩ := R.support_in k x hi
      obtain ⟨v, hv, hcv⟩ := R.support_out k z hn
      exact hcv ((same_sector hF hk hu hv).mp hcu)
    simp [ho]
  · simp [hk]

theorem rest_vacuum {z : W} (hz : ∀ k, R.outside k z = 0) (x : V) :
    R.rest x z = R.cross x := by simp [rest, cross, hz]

end Rows

/-- The vacuum cross-pole matrix elements are finite sums of monomial
moments. Only this restriction requires the large-flux expansion. -/
structure Assembly (V H : Type) [NormedAddCommGroup H] (a b : ℕ) where
  free : ℕ → Type
  vacuum : ∀ n, free n
  size : ℕ → ℕ
  rows : ∀ n, Rows V (free n) H (n+2) a b (size n)
  empty : ∀ n k, (rows n).outside k (vacuum n) = 0
  moments : ∀ x, ∃ m : ℕ, ∃ f : Fin m → CrossTerm,
    ∀ᶠ n in atTop, (rows n).cross x = ∑ i, (f i).eval n

def Assembly.exterior (C : Assembly V H a b) : Exterior V where
  free := C.free
  vacuum := C.vacuum
  residual := fun n => (C.rows n).rest
  nonneg := Eventually.of_forall fun n => (C.rows n).rest_nonneg
  expansion := by
    intro x
    obtain ⟨k,f,h⟩ := C.moments x
    exact ⟨k, f, h.mono fun n hn => ((C.rows n).rest_vacuum (C.empty n) x).trans hn⟩

end
end FQHEResearch.StaticD03