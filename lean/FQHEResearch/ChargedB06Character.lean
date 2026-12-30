import FQHEResearch.ChargedB06Occupations
import FQHEResearch.ChargedB06Eight

/-! Weight characters in B.31. A filled shell has weight zero. A
removed orbital therefore contributes the negative of its own weight.
In either exterior square the two missing orbitals are distinct. -/

namespace FQHEResearch.ChargedB06.Shell

def deficit : Orbital → ℤ
  | .inl i => 2*(i.val : ℤ)-3
  | .inr i => 2*(i.val : ℤ)-5

def weight (s : Holes) := ∑ i ∈ missing s, deficit i

abbrev At (l : ℕ) := {s : Holes // weight s = 2*(l : ℤ)}

def character (l : ℕ) := Fintype.card (At l)

theorem character_values :
    character 0 = 9 ∧ character 1 = 7 ∧ character 2 = 6 ∧
    character 3 = 3 ∧ character 4 = 2 ∧ character 5 = 0 := by
  decide +kernel

theorem weight_span (p : ℕ) (hp : 1 ≤ p) (C : Lift) (l : ℕ) :
    Module.finrank ℂ (branch p C (fun i : At l => i.val)) = character l :=
  finrank_span_eq_card ((projected_independent p hp C).comp _ Subtype.val_injective)

/-- The multiplicity of spin l is the first difference of the
nonnegative weight dimensions at l and l+1. -/
def twoLevel (l : ℕ) := character l - character (l+1)

theorem two_level_spins :
    twoLevel 4 = 2 ∧ twoLevel 3 = 1 ∧ twoLevel 2 = 3 ∧ twoLevel 1 = 1 ∧ twoLevel 0 = 2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := character_values
  simp [twoLevel, h₀, h₁, h₂, h₃, h₄, h₅]

noncomputable def excess (p l : ℕ) :=
  Module.finrank ℂ (sector 8 10 (40-l) p) - twoLevel l

theorem spin_differences (p : ℕ) (hp : 1 ≤ p) :
    excess p 4 = 0 ∧ excess p 3 = 0 ∧ excess p 2 = 2 ∧ excess p 1 = 1 ∧ excess p 0 = 2 := by
  obtain ⟨a,b,c,d,e⟩ := eight_multiplicities p hp
  obtain ⟨h₄,h₃,h₂,h₁,h₀⟩ := two_level_spins
  simp [excess, a, b, c, d, e, h₀, h₁, h₂, h₃, h₄]

theorem excess_count (p : ℕ) (hp : 1 ≤ p) :
    9*excess p 4 + 7*excess p 3 + 5*excess p 2 + 3*excess p 1 + excess p 0 = 15 := by
  obtain ⟨a,b,c,d,e⟩ := spin_differences p hp
  rw [a,b,c,d,e]

end FQHEResearch.ChargedB06.Shell
