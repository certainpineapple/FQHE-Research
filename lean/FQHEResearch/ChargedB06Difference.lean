import FQHEResearch.ChargedB06Eigen
import FQHEResearch.ChargedB06Quotient

/-! B.31 and B.28. Take adjacent magnetic dimensions inside the
physical projected sector. The orthogonal difference then gives
the literal quotient with its induced angular momentum operators. -/

open Module
namespace FQHEResearch.ChargedB06
open JainA09Invariant Shell

variable {p : ℕ} {g : ℕ → ℝ} {g6 : ℝ}

noncomputable def remainder (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) := eight p g g6 ⊓ (cf p)ᗮ

noncomputable abbrev quotientSpace (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) :=
  relativeSpace (eight p g g6) (cf p)

theorem cf_spins (hp : 1 ≤ p) (l : ℕ) (hl : l ≤ 4) :
    multiplicity (cf p) l = twoLevel l := by
  let b := 8*(p*7+3)/2
  have hb : 5 ≤ b := by unfold b; omega
  have he : b-(l+1)+1 = b-l := by omega
  have h := JainA09Multiplicity.adjacent (t:=b-(l+1)) (cf_invariant hp)
    (by rw [Finset.card_univ,Fintype.card_fin]; unfold b; omega)
  rw [he] at h
  change finrank ℂ (magnetic p l) =
    finrank ℂ (magnetic p (l+1)) + multiplicity (cf p) l at h
  rw [magnetic_count hp l (by omega),magnetic_count hp (l+1) (by omega)] at h
  unfold twoLevel
  omega

variable (hp : 1 ≤ p) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hp hg hg6

theorem remainder_invariant : Invariant Finset.univ (remainder p g g6) :=
  (kernel_invariant hg hg6).inf (cf_invariant hp).orth

theorem remainder_dimension : finrank ℂ (remainder p g g6) = 15 := by
  have h := split_dimension (cf_le hp hg hg6)
  rw [eight_dimension hp hg hg6,cf_dimension hp] at h
  unfold remainder
  omega

theorem quotient_dimension : finrank ℂ (quotientSpace p g g6) = 15 :=
  (classEquiv (cf_le hp hg hg6)).finrank_eq.symm.trans (remainder_dimension hp hg hg6)

theorem remainder_spin (l : ℕ) (hl : l ≤ 4) :
    multiplicity (remainder p g g6) l = excess p l := by
  unfold remainder
  rw [excess,← eight_spin hp hg hg6 l hl,← cf_spins hp l hl,
    split_spins (cf_le hp hg hg6) (cf_invariant hp),Nat.add_sub_cancel_left]

theorem remainder_spins :
    multiplicity (remainder p g g6) 2 = 2 ∧
    multiplicity (remainder p g g6) 1 = 1 ∧
    multiplicity (remainder p g g6) 0 = 2 ∧
    ∀ l, 2 < l → multiplicity (remainder p g g6) l = 0 := by
  obtain ⟨a,b,c,d,e⟩ := spin_differences p hp
  have h := remainder_spin hp hg hg6
  refine ⟨(h 2 (by decide)).trans c,(h 1 (by decide)).trans d,
    (h 0 (by decide)).trans e,fun l hl => ?_⟩
  by_cases hu : l ≤ 4
  · rw [h _ hu]
    rcases (show l = 3 ∨ l = 4 by omega) with rfl | rfl
    · exact b
    · exact a
  have hz := eight_above hp hg hg6 l (by omega)
  rw [split_spins (cf_le hp hg hg6) (cf_invariant hp)] at hz
  exact (Nat.add_eq_zero_iff.mp hz).2

end FQHEResearch.ChargedB06
