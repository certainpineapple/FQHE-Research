import FQHEResearch.StaticD03FluxLimit
import FQHEResearch.StaticD03TKMatch

/-! The four inputs of D.7 and the opposite-pole mixed Schur difference
for five particles. The integer l is p−1. -/

namespace FQHEResearch.StaticD03.Sphere
open Plane Chart Filter Topology
noncomputable section

variable {l : ℕ} {ι κ ι₀ κ₀ : Type} [Fintype ι] [Fintype κ] [Fintype ι₀] [Fintype κ₀]
    (A : Sector l (3*l) (vandermonde^l) ι) (B : Sector l l (delta^l) κ)
    (U : Sector l (3*(l+2)) (vandermonde^(l+2)) ι₀) (V : Sector l (l+2) (delta^(l+2)) κ₀)

def mixed (N : ℕ) :=
  sphereEnergy A B N - sphereEnergy A V N - sphereEnergy U B N + sphereEnergy U V N

theorem mixed_limit :
    Tendsto (mixed A B U V) atTop (𝓝 (Chart.difference A B)) := by
  have hu := U.localBlock.zero_lift (U.inactive (inactive_triple l))
  have hv := V.localBlock.zero_lift (V.inactive (inactive_pair l))
  have ht := (((strict_limit A B A.north_strict).sub (strict_limit A V A.north_strict)).sub
    (zero_limit U B hu B.south_lift)).add (zero_limit U V hu hv)
  rw [Block.plane_passive _ _ A.north_strict (V.inactive (inactive_pair l)),
    sub_zero,add_zero] at ht
  exact ht

theorem nonadditive :
    ∃ δ > 0, Tendsto (mixed A B U V) atTop (𝓝 δ) :=
  ⟨_, difference_pos A B, mixed_limit A B U V⟩

/-- At exponent one use the explicit 19- and 6-dimensional lists,
which have been checked to be complete bases of the same sectors. -/
def energies (l : ℕ) : ℕ → ℝ :=
  if l = 1 then
    mixed TK.A TK.B (north 1 3 (.inr rfl)) (south 1 3 (.inr rfl))
  else mixed (north l l (.inl rfl)) (south l l (.inl rfl))
    (north l (l+2) (.inr rfl)) (south l (l+2) (.inr rfl))

def deltaAt (l : ℕ) :=
  if l = 1 then Chart.difference TK.A TK.B else deltaP l

theorem opposite_poles {p : ℕ} (hp : 1 ≤ p) :
    0 < deltaAt (p-1) ∧ Tendsto (energies (p-1)) atTop (𝓝 (deltaAt (p-1))) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  simp only [Nat.succ_sub_one, deltaAt, energies]
  split_ifs
  · exact ⟨difference_pos _ _, mixed_limit _ _ _ _⟩
  · exact ⟨deltaP_pos _, mixed_limit _ _ _ _⟩

theorem tk_fraction : deltaAt (2-1) = 54130344250743 / 935358180945625 :=
  TK.exact_difference

theorem tk_opposite_poles :
    Tendsto (energies (2-1)) atTop (𝓝 (54130344250743 / 935358180945625)) := by
  rw [← tk_fraction]
  exact (opposite_poles (p := 2) (by decide)).2

end
end FQHEResearch.StaticD03.Sphere