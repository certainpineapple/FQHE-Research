import FQHEResearch.ChargedB09ExteriorWord
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic

namespace FQHEResearch.ChargedB09

/-- An old→new adjacent occupied row move; this is the actual matrix
edge of the transpose of the raising action. -/
def exteriorEdge {k : ℕ} (S T : Finset (ShellRow k)) (a b : ShellRow k) : Prop :=
  a ∈ S ∧ b ∉ S ∧ b.val = a.val+1 ∧ a.val ≠ 3 ∧ a.val ≠ 9 ∧
    T = adjacentMove S a b

instance {k : ℕ} (S T : Finset (ShellRow k)) (a b : ShellRow k) :
    Decidable (exteriorEdge S T a b) := by unfold exteriorEdge; infer_instance

/-- Real integer raising/lowering matrix entries in the original
monomial exterior basis. Both matrices refer to the same edge set,
so there is no artificial reordering or quadrature. -/
def exteriorUpN {k h : ℕ} (S T : ExteriorRows k h) : ℕ :=
  ∑ a : ShellRow k, ∑ b : ShellRow k,
    if exteriorEdge S.val T.val a b then orbit b.val else 0

def exteriorDownN {k h : ℕ} (T S : ExteriorRows k h) : ℕ :=
  ∑ a : ShellRow k, ∑ b : ShellRow k,
    if exteriorEdge S.val T.val a b then 3+2*level k a.val-orbit a.val else 0

/-- The original factorial gauge gives the weighted matrix adjoint
identity on every finite exterior sector. -/
theorem exterior_weighted_adjointN {k h : ℕ} (S T : ExteriorRows k h) :
    exteriorUpN S T * configGauge S.val =
      configGauge T.val * exteriorDownN T S := by
  unfold exteriorUpN exteriorDownN
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases he : exteriorEdge S.val T.val a b
  · rw [if_pos he,if_pos he]
    obtain ⟨ha,hb,hab,h3,h9,hT⟩ := he
    rw [hT]
    exact (configGauge_adjacent S.val a b ha hb hab h3 h9).trans (Nat.mul_comm _ _)
  · simp [he]

def exteriorUpMatrix (k h : ℕ) : Matrix (ExteriorRows k h) (ExteriorRows k h) ℂ :=
  fun S T => exteriorUpN S T

def exteriorDownMatrix (k h : ℕ) : Matrix (ExteriorRows k h) (ExteriorRows k h) ℂ :=
  fun T S => exteriorDownN T S

theorem exterior_weighted_adjoint (k h : ℕ) (S T : ExteriorRows k h) :
    star (exteriorUpMatrix k h S T)*((configGauge S.val : ℕ):ℂ) =
      ((configGauge T.val : ℕ):ℂ)*exteriorDownMatrix k h T S := by
  simp only [exteriorUpMatrix,exteriorDownMatrix,star_natCast]
  exact_mod_cast exterior_weighted_adjointN S T

/-- An adjacent move is closed in the true fixed-h sector, and its
forward bit word is precisely one sparse transpose entry. -/
theorem exteriorEdge_trans {k h : ℕ} {S T : ExteriorRows k h} {a b : ShellRow k}
    (he : exteriorEdge S.val T.val a b) :
    (configWord T.val,(orbit b.val : ℤ)) ∈ trans k (configWord S.val) := by
  obtain ⟨ha,hb,hab,h3,h9,hT⟩ := he
  rw [hT]
  exact trans_of_adjacent _ _ _ ha hb hab h3 h9

end FQHEResearch.ChargedB09
