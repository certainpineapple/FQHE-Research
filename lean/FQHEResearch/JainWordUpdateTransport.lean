import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic

open scoped BigOperators
namespace FQHEResearch.JainWordUpdateTransport

variable {I : Type*} [Fintype I] [DecidableEq I]

def hybrid (base target : I → ℕ) (S : Finset I) : I → ℕ :=
  fun i => if i∈S then target i else base i

theorem hybrid_insert (base target : I → ℕ) (S : Finset I) (i : I) :
    hybrid base target (insert i S)=Function.update (hybrid base target S) i (target i) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [hybrid]
  · simp [hybrid,h,Function.update_of_ne h]

/-- Exact propagation of an identity under local coefficient
updates, for arbitrary word length and arbitrary target offsets.
No source of approximation: the same triangular R/S transform
determines the entire finite family from its native coefficients. -/
theorem transport_updates
    (F G : (I → ℕ) → (I → Bool) → ℝ)
    (valid : (I → Bool) → Prop)
    (hvalid : ∀ s i,valid s → valid (Function.update s i false))
    (base target : I → ℕ)
    (hbase : ∀ s,valid s → F base s=G base s)
    (hF : ∀ o s i p,valid s →
      F (Function.update o i p) s=F o s+
        if s i then ((o i : ℝ)-(p : ℝ))*F o (Function.update s i false) else 0)
    (hG : ∀ o s i p,valid s →
      G (Function.update o i p) s=G o s+
        if s i then ((o i : ℝ)-(p : ℝ))*G o (Function.update s i false) else 0)
    (s : I → Bool) (hs : valid s) : F target s=G target s := by
  classical
  have h (S : Finset I) : ∀ w,valid w →
      F (hybrid base target S) w=G (hybrid base target S) w := by
    induction S using Finset.induction_on with
    | empty =>
      intro w hw
      simpa [hybrid] using hbase w hw
    | @insert i S hi ih =>
      intro w hw
      rw [hybrid_insert,hF _ _ _ _ hw,hG _ _ _ _ hw,
        ih w hw,ih (Function.update w i false) (hvalid w i hw)]
  have he : hybrid base target Finset.univ=target := by funext i; simp [hybrid]
  rw [← he]
  exact h Finset.univ s hs

end FQHEResearch.JainWordUpdateTransport
