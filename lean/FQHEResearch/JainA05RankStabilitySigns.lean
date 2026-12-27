import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Paper I, §11. Occupied row sets index the ordered exterior basis.
Insertion of a row contributes one minus sign per earlier occupied row. -/

namespace FQHEResearch.JainA05RankStability.Exterior

variable {K : Type*} [LinearOrder K]

private noncomputable def crossing (a b : K) : ℂ := if b < a then -1 else 1

noncomputable def insertion (a : K) (s : Finset K) : ℂ :=
  ∏ b ∈ s, crossing a b

theorem insertion_formula (a : K) (s : Finset K) :
    insertion a s = ∏ b ∈ s, (if b < a then (-1 : ℂ) else 1) := rfl

theorem insertion_map {G : Type*} [LinearOrder G] {f : K ↪ G} (hf : StrictMono f)
    (i : K) (s : Finset K) : insertion (f i) (s.map f) = insertion i s := by
  simp only [insertion, Finset.prod_map, crossing, hf.lt_iff_lt]

theorem insertion_sq (a : K) (s : Finset K) :
    insertion a s * insertion a s = 1 := by
  unfold insertion
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro b _
  simp only [crossing]
  split <;> simp

theorem insertion_star (a : K) (s : Finset K) :
    star (insertion a s) = insertion a s := by
  simp [insertion, crossing, Complex.star_def, apply_ite]

variable [Fintype K]

/-- Complement orientation up to the fixed degree phase (-1)^(s choose 2).
The phase cancels when transporting a degree-preserving operator. -/
noncomputable def orientation (s : Finset K) : ℂ :=
  ∏ i ∈ s, insertion i Finset.univ

theorem insertion_compl (a : K) (s : Finset K) :
    insertion a s * insertion a sᶜ = insertion a Finset.univ :=
  Finset.prod_mul_prod_compl _ _

theorem orientation_sq (s : Finset K) : orientation s * orientation s = 1 := by
  unfold orientation
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => insertion_sq i _

private theorem split_sign {s : Finset K} {i j : K} (hi : i ∈ s) (hj : j ∉ s) (a : K) :
    insertion a Finset.univ =
      (crossing a i * insertion a (s.erase i)) *
        (crossing a j * insertion a (sᶜ.erase j)) := by
  unfold insertion
  rw [Finset.mul_prod_erase _ _ hi, Finset.mul_prod_erase _ _ (Finset.mem_compl.mpr hj),
    Finset.prod_mul_prod_compl]

/-- On the complementary wedge the reverse replacement has the opposite
sign after both complement orientations are included. -/
theorem replacement_sign {s : Finset K} {i j : K} (hi : i ∈ s) (hj : j ∉ s) :
    orientation (insert j (s.erase i)) * orientation s *
        (insertion i (sᶜ.erase j) * insertion j (sᶜ.erase j)) =
      -(insertion j (s.erase i) * insertion i (s.erase i)) := by
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  have hc : crossing i j * crossing j i = -1 := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp [crossing, h, not_lt_of_ge h.le]
    · simp [crossing, h, not_lt_of_ge h.le]
  have h₁ : orientation s = insertion i Finset.univ * orientation (s.erase i) :=
    (Finset.mul_prod_erase s (fun a => insertion a Finset.univ) hi).symm
  have h₂ : orientation (insert j (s.erase i)) =
      insertion j Finset.univ * orientation (s.erase i) :=
    Finset.prod_insert (fun h => hj (Finset.mem_erase.mp h).2)
  have hii : crossing i i = 1 := if_neg (lt_irrefl i)
  have hjj : crossing j j = 1 := if_neg (lt_irrefl j)
  rw [h₁, h₂, split_sign hi hj i, split_sign hi hj j, hii, hjj]
  calc
    _ = (crossing i j * crossing j i) *
        (orientation (s.erase i) * orientation (s.erase i)) *
        (insertion i (sᶜ.erase j) * insertion i (sᶜ.erase j)) *
        (insertion j (sᶜ.erase j) * insertion j (sᶜ.erase j)) *
        (insertion j (s.erase i) * insertion i (s.erase i)) := by ring
    _ = _ := by rw [hc, orientation_sq, insertion_sq, insertion_sq]; simp

end FQHEResearch.JainA05RankStability.Exterior
