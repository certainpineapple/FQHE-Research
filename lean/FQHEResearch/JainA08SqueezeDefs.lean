import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Order.Fin.Basic

/-! Paper I, §21. Occupations are increasing (weakly for bosons). -/

open scoped BigOperators
namespace FQHEResearch.JainA08Squeeze

variable {n : ℕ}

def prefixSum (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < k then a i else 0

def Legal (fermion : Prop) (a : Fin n → ℕ) : Prop :=
  Monotone a ∧ (fermion → StrictMono a)

def Dominates (r a : Fin n → ℕ) : Prop :=
  prefixSum a n = prefixSum r n ∧ ∀ k : ℕ, k ≤ n → prefixSum r k ≤ prefixSum a k

/-- One inward transfer, before restoring the increasing order. -/
def transfer (r : Fin n → ℕ) (i j : Fin n) (t : ℕ) (l : Fin n) : ℕ :=
  if l = i then r i + t else if l = j then r j - t else r l

/-- A squeeze can move by any positive amount up to equalization.
The permutation allows arbitrary reordering after the transfer. -/
def Squeeze (fermion : Prop) (r a : Fin n → ℕ) : Prop :=
  Legal fermion r ∧ Legal fermion a ∧
    ∃ (i j : Fin n) (t : ℕ) (σ : Equiv.Perm (Fin n)),
      i < j ∧ 0 < t ∧ r i + t ≤ r j - t ∧ ∀ l, a (σ l) = transfer r i j t l

/-- The reflexive transitive closure permits the root itself. -/
def Reachable (fermion : Prop) : (Fin n → ℕ) → (Fin n → ℕ) → Prop :=
  Relation.ReflTransGen (Squeeze fermion)

theorem prefix_total (a : Fin n → ℕ) : prefixSum a n = ∑ i, a i := by
  simp [prefixSum, Fin.isLt]

theorem Dominates.refl (r : Fin n → ℕ) : Dominates r r :=
  ⟨rfl, fun _ _ => le_rfl⟩

theorem Dominates.trans {r a b : Fin n → ℕ} (h : Dominates r a) (g : Dominates a b) :
    Dominates r b :=
  ⟨g.1.trans h.1, fun k hk => (h.2 k hk).trans (g.2 k hk)⟩

end FQHEResearch.JainA08Squeeze
