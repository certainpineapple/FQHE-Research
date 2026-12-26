import FQHEResearch.JainA04ActualTarget
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators
namespace FQHEResearch.JainA04LiteralMatrices

noncomputable def MR : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]

noncomputable def MS (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-5-x,x;-x,x-2]

def rowVector (z : ℝ×ℝ) : Fin 2 → ℝ := ![z.1,z.2]
noncomputable def endpointColumn (x : ℝ) : Fin 2 → ℝ := ![x,x-2]

end FQHEResearch.JainA04LiteralMatrices
