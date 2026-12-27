import FQHEResearch.JainA08GraphRootFour
import FQHEResearch.JainA08GraphCoordinates

/-! Paper I, §24, Eq. (sq:coeff). The root normalization fixes exactly
one of the graph coordinates. The graph sum is unaveraged. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA02AlgebraicZeroUpper

variable {N n p : ℕ}

def rootLayer (hn : 2 ≤ n) : Layers n :=
  ⟨if n = 2 then 0 else 1, by split <;> omega⟩

noncomputable def rootValue (n : ℕ) : ℂ :=
  if n = 2 then -8 else (-1:ℂ)^(n-3).choose 2 * 32 * ((n-3).factorial : ℂ)

theorem rootValue_ne (n : ℕ) : rootValue n ≠ 0 := by
  unfold rootValue
  split
  · norm_num
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The coefficient of the literal labelled Jain root in each graph. -/
theorem graph_root_coeff (hN : N+1 = 2*n) (hn : 2 ≤ n) (p : ℕ) (hp : 1 ≤ p)
    (i : Layers n) :
    coeff (rootLabel hN p) (graph hN p i) =
      if i = rootLayer hn then rootValue n else 0 := by
  by_cases h : n = 2
  · subst n
    have he : i = rootLayer hn := Fin.ext (by simp [rootLayer])
    rw [graph_root_four hN p hp,if_pos he,rootValue,if_pos rfl]
  · rw [graph_root_large hN (by omega) p hp]
    simp [rootLayer,rootValue,h,Fin.ext_iff]

variable {hN : N+1 = 2*n}

theorem root_coordinate (hn : 2 ≤ n) (hp : 1 ≤ p)
    (f : algebraicZeroSpace N n p hN) :
    coeff (rootLabel hN p) f.val = coordinate hp f (rootLayer hn) * rootValue n := by
  rw [graph_expansion hp f,coeff_sum]
  simp only [coeff_smul,graph_root_coeff hN hn p hp,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem root_normalized_iff (hn : 2 ≤ n) (hp : 1 ≤ p)
    (f : algebraicZeroSpace N n p hN) :
    coeff (rootLabel hN p) f.val = 1 ↔ coordinate hp f (rootLayer hn) = (rootValue n)⁻¹ := by
  rw [root_coordinate hn hp f, ← one_div, eq_div_iff (rootValue_ne n)]

end FQHEResearch.JainA08Graph
