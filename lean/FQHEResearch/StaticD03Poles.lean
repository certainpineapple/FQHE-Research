import FQHEResearch.StaticD03Sector

/-! Concrete finite sectors and the strict plane difference. No
existence of orbital frames or hypotheses on contact matrices remain. -/

namespace FQHEResearch.StaticD03.Chart
open Block Plane Filter Topology
noncomputable section

instance occupationFintype (s l d : ℕ) : Fintype (Occupation s l d) :=
  Fintype.ofFinite _

def north (l r : ℕ) (hr : r = l ∨ r = l+2) :
    Sector l (3*r) (vandermonde^r) (Occupation 3 l (3*r)) :=
  Sector.make _ (representative_basis 3 l (3*r)) (north_input l r hr)

def south (l r : ℕ) (hr : r = l ∨ r = l+2) :
    Sector l r (delta^r) (Occupation 2 l r) :=
  Sector.make _ (representative_basis 2 l r) (south_input l r hr)

variable {ι κ ι₀ κ₀ : Type} [Fintype ι] [Fintype κ] [Fintype ι₀] [Fintype κ₀] {l : ℕ}
  (A : Sector l (3*l) (vandermonde^l) ι) (B : Sector l l (delta^l) κ)
  (U : Sector l (3*(l+2)) (vandermonde^(l+2)) ι₀) (V : Sector l (l+2) (delta^(l+2)) κ₀)

def difference := plane A.localBlock B.localBlock - A.localBlock.alone

theorem difference_pos : 0 < difference A B :=
  plane_gap _ _ A.north_strict B.south_contact

theorem occupation_limit
    (E₁₁ : Exterior (ι → κ → ℝ)) (E₁₀ : Exterior (ι → κ₀ → ℝ))
    (E₀₁ : Exterior (ι₀ → κ → ℝ)) (E₀₀ : Exterior (ι₀ → κ₀ → ℝ)) :
    Tendsto (mixed A.localBlock B.localBlock U.localBlock V.localBlock
      E₁₁ E₁₀ E₀₁ E₀₀) atTop (𝓝 (difference A B)) :=
  mixed_limit _ _ _ _ _ _ _ _ A.north_strict B.south_lift
    (U.inactive (inactive_triple l)) (V.inactive (inactive_pair l))

def deltaP (l : ℕ) := difference (north l l (.inl rfl)) (south l l (.inl rfl))

theorem deltaP_pos (l : ℕ) : 0 < deltaP l := difference_pos _ _

end
end FQHEResearch.StaticD03.Chart