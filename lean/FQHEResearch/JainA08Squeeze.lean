import FQHEResearch.JainA08SqueezeForward
import FQHEResearch.JainA08SqueezeTransfer

/-! Paper I, §21. Dominance is equivalent to a sequence of physical squeezes
for both exchange statistics. Neither the particle count nor the cutoff is fixed. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Squeeze

variable {n : ℕ} {fermion : Prop} {r a : Fin n → ℕ} {i j : Fin n}

private theorem Pair.prefix_eq (h : Pair r a i j) {k : ℕ} (hk : j.val < k) :
    prefixSum (transfer r i j 1) k = prefixSum r k := by
  have hij := h.lt
  have hj := h.surplus
  have H (l : Fin n) :
      (if l.val < k then transfer r i j 1 l else 0) + (if l = j then 1 else 0) =
      (if l.val < k then r l else 0) + (if l = i then 1 else 0) := by
    by_cases hi : l = i
    · subst l
      simp [transfer, hij.ne, show i.val < k by omega]
    by_cases he : l = j
    · subst l
      simp [transfer, hij.ne', hk]
      omega
    simp [transfer, hi, he]
  have g := Finset.sum_congr (s₁ := Finset.univ) rfl fun l _ => H l
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at g
  exact Nat.add_right_cancel g

private theorem Pair.dominates (h : Pair r a i j) (hd : Dominates r a) :
    Dominates (transfer r i j 1) a := by
  refine ⟨hd.1.trans (h.prefix_eq j.isLt).symm, fun k hk => ?_⟩
  by_cases hb : j.val < k
  · rw [h.prefix_eq hb]
    exact hd.2 k hk
  unfold prefixSum
  apply Finset.sum_le_sum
  intro l _
  by_cases hl : l.val < k
  · rw [if_pos hl, if_pos hl]
    have hlj : l < j := by omega
    by_cases e : l = i
    · simpa [transfer, e] using h.deficit
    simpa [transfer, e, hlj.ne] using h.before l hlj
  simp [hl]

/-- Total unsigned deviation from the target. A unit squeeze at a chosen
pair removes one unit each of surplus and deficit. -/
private def deviation (r a : Fin n → ℕ) : ℕ :=
  ∑ l, (r l - a l + (a l - r l))

private theorem Pair.decreases (h : Pair r a i j) :
    deviation (transfer r i j 1) a < deviation r a := by
  have hi := h.deficit
  have hj := h.surplus
  have hij := h.lt
  unfold deviation
  apply Finset.sum_lt_sum
  · intro l _
    by_cases e : l = i
    · subst l
      simp only [transfer, if_true]
      omega
    by_cases g : l = j
    · subst l
      simp only [transfer, if_neg hij.ne', if_true]
      omega
    simp [transfer, e, g]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [transfer, if_true]
    omega

theorem Dominates.reachable (hd : Dominates r a) (hr : Legal fermion r)
    (ha : Legal fermion a) : Reachable fermion r a := by
  induction hm : deviation r a using Nat.strong_induction_on generalizing r with
  | h d ih =>
    by_cases he : r = a
    · subst r
      exact Relation.ReflTransGen.refl
    obtain ⟨i, j, h⟩ := hd.pair he
    have hy := h.legal hr ha
    have step : Squeeze fermion r (transfer r i j 1) := by
      refine ⟨hr, hy, i, j, 1, Equiv.refl _, h.lt, Nat.one_pos, ?_, fun _ => rfl⟩
      have hi := h.deficit
      have hj := h.surplus
      have ht := ha.1 h.lt.le
      omega
    exact Relation.ReflTransGen.head step
      (ih _ (hm ▸ h.decreases) (h.dominates hd) hy rfl)

/-- An inward transfer never creates a physical orbital beyond the flux cutoff. -/
theorem Squeeze.flux_bound (h : Squeeze fermion r a) {F : ℕ}
    (hr : ∀ l, r l ≤ F) (l : Fin n) : a l ≤ F := by
  obtain ⟨_, _, u, v, t, σ, _, _, hgap, hs⟩ := h
  obtain ⟨m, rfl⟩ := σ.surjective l
  rw [hs, transfer]
  have hv := hr v
  have hm := hr m
  split_ifs <;> omega

/-- In particular every configuration along a path from a flux-bounded
root lies in the same single-particle cutoff. -/
theorem Reachable.flux_bound (h : Reachable fermion r a) {F : ℕ}
    (hr : ∀ l, r l ≤ F) : ∀ l, a l ≤ F := by
  induction h with
  | refl => exact hr
  | tail _ step ih => exact step.flux_bound ih

/-- Equation (sq:dom). The forward direction permits transfers of arbitrary
size and reordering. Unit transfers alone suffice for the converse. -/
theorem reachable_iff_dominates (hr : Legal fermion r) (ha : Legal fermion a) :
    Reachable fermion r a ↔ Dominates r a :=
  ⟨Reachable.dominates, fun hd => hd.reachable hr ha⟩

end FQHEResearch.JainA08Squeeze
