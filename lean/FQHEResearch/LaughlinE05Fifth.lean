import FQHEResearch.LaughlinE05Families

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

def fifthTerms (L : ℕ) : ∀ n, Block n L
  | 0 => 0
  | 1 => 0
  | 2 => squareFamily (pairFamily L)
  | 3 => squareFamily (tripleFamily L)
  | _+4 => 0

theorem zero_penalty (a L : ℕ) : Penalty (0 : Block a L) := by
  intro x
  exact ⟨rfl,le_rfl,fun _ _ => rfl⟩

theorem zero_local (a L : ℕ) : Local (0 : Block a L) := by
  exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun _ _ => by simp⟩

theorem fifth_penalty (L j : ℕ) : Penalty (fifthTerms L j) := by
  match j with
  | 0 => exact zero_penalty _ _
  | 1 => exact zero_penalty _ _
  | 2 => exact squareFamily_penalty _
  | 3 => exact squareFamily_penalty _
  | n+4 => exact zero_penalty _ _

theorem fifth_local (L j : ℕ) : Local (fifthTerms L j) := by
  match j with
  | 0 => exact zero_local _ _
  | 1 => exact zero_local _ _
  | 2 => exact squareFamily_local _
  | 3 => exact squareFamily_local _
  | n+4 => exact zero_local _ _

end
end FQHEResearch.LaughlinE05

