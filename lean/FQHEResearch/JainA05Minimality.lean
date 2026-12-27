import FQHEResearch.JainA05AnyOrder
import FQHEResearch.JainA05SixExistence
import FQHEResearch.JainA10Growing

/-! Paper I, §8. Six-body minimality and the common cutoff.
The explicit shell bound is sufficient. It is obtained from the
finite-sphere separation proof, including the bosonic case. -/

open Filter
namespace FQHEResearch.JainA05Minimality
open JainA02OriginalEq13 JainA05Eigenspace JainA05BodySum JainA05Uniform
open JainA05AnyOrder JainA05Inclusion JainA05SixExistence JainA10Window

variable {k p T : ℕ}

theorem fixed_cutoff (hp : 1 ≤ p) (T : ℕ) :
    ∀ᶠ k in atTop, Obstruction k p T hp := by
  filter_upwards [fixed hp T] with k hk
  exact obstruction hp hk

/-- If an eigenvalue is simple, both the body order and the common
cutoff must reach the stated minima. Every group of order at least
six may even use an independent truncated operator. -/
theorem necessary (hp : 1 ≤ p) (hsize : T+70*p+128 ≤ k+3)
    {r : ℕ} {B : Terms (N k) (flux k p)} {A : Blocks (flux k p)}
    (ha : Uniform p (min r 5) T B A) (hc : HighCutoff r T B)
    {b E : ℂ} (he : interaction r b B (target k p hp) = E • target k p hp)
    (hs : Module.finrank ℂ (sector p (interaction r b B) E) = 1) :
    6 ≤ r ∧ 15*p+3 ≤ T := by
  have ho := JainA10Growing.finite_shell hp hsize
  have hn : ¬ Degeneracy k p r b E B := by
    intro hd
    have hh := hd.dimension
    rw [hs,count_eq] at hh
    omega
  constructor
  · by_contra! hr
    rw [min_eq_left (by omega : r ≤ 5)] at ha
    exact hn (ho r (by omega) B A ha b E he)
  · by_contra! ht
    exact hn (all_orders hp ht ho ha hc he)

/-- A05, in one shell with no dependence between the coefficients
at different sizes. The last clause uses the A01 parent itself. -/
theorem original_minimality (hp : 1 ≤ p) (T : ℕ) :
    ∀ᶠ k in atTop, Obstruction k p T hp ∧
      (T < 15*p+3 → ∀ r (B : Terms (N k) (flux k p)) (A : Blocks (flux k p)),
        Uniform p (min r 5) T B A → HighCutoff r T B → ∀ b E,
        interaction r b B (target k p hp) = E • target k p hp →
          Degeneracy k p r b E B) ∧
      (15*p+3 ≤ T → ∃ B : Terms (N k) (flux k p), CommonCutoff 6 T B ∧
        interaction 6 0 B (target k p hp) = 0 ∧
        Module.finrank ℂ (sector p (interaction 6 0 B) 0) = 1) := by
  filter_upwards [fixed_cutoff hp T] with k ho
  exact ⟨ho,fun ht _ _ _ ha hc _ _ he => all_orders hp ht ho ha hc he,
    six_suffices k p hp⟩

end FQHEResearch.JainA05Minimality
