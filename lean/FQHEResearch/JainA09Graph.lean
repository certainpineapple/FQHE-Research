import FQHEResearch.JainA06Graphs
import FQHEResearch.JainA09LocalCount

/-! Paper I, §28. The residual graph of the explicit counterexample.
The first two edges are single. Each edge across the two triples
then occurs twice. -/

open MvPolynomial
namespace FQHEResearch.JainA09Graph
open FQHEResearch
open JainA02RelativeIdeal JainA02GlobalRaise JainA02PhysicalDelta
open JainA02SingletRelative JainA02AlgebraicZeroUpper
open JainA02FluxBasis JainA08Occupation JainA06

def edges : Edges 5 20 :=
  ![(0,3),(1,4),(0,3),(0,3),(0,4),(0,4),(0,5),(0,5),(1,3),(1,3),
    (1,4),(1,4),(1,5),(1,5),(2,3),(2,3),(2,4),(2,4),(2,5),(2,5)]

abbrev Perm6 := Equiv.Perm (Fin 6)

noncomputable def term (σ : Perm6) : P 5 :=
  ∏ i, (X (σ (edges i).1) - X (σ (edges i).2))

noncomputable def S : P 5 := ∑ σ : Perm6, term σ

noncomputable def examplePoly := Delta 5 ^ (2-1) * S

theorem symmetric_peak : SymPeak S 20 := by
  constructor
  · intro τ
    rw [S,map_sum,← Equiv.sum_comp (Equiv.mulLeft τ) term]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [term,map_prod,map_sub,rename_X]
    rfl
  · rw [S,globalRaise_sum]
    apply Finset.sum_eq_zero
    intro σ _
    exact globalRaise_prod_zero _ _ (fun _ _ => globalRaise_diff _ _)
  · apply IsHomogeneous.sum
    intro σ _
    simpa only [Fintype.card_fin,pow_one,mul_one] using diff_prod_grade
      (fun i => σ (edges i).1) (fun i => σ (edges i).2) 1

def count (a : Fin 6) : ℕ :=
  ∑ i, (if a = (edges i).1 ∨ a = (edges i).2 then 1 else 0)

theorem bounded (i : Fin 6) : degreeOf i S ≤ 7 := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro σ _
  obtain ⟨a,rfl⟩ := σ.surjective i
  have hc : count a ≤ 7 := by fin_cases a <;> decide
  apply (degreeOf_prod_le _ _ _).trans
  apply le_trans _ hc
  apply Finset.sum_le_sum
  intro j _
  apply (degreeOf_sub_le _ _ _).trans
  simp only [degreeOf_X,σ.injective.eq_iff]
  split_ifs <;> omega

theorem example_flux : examplePoly ∈ FluxSpace 5 12 := by
  intro i
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add_right (degreeOf_pow_le _ _ _) _).trans
  rw [Delta_coordinate_degree]
  exact Nat.add_le_add_left (bounded i) 5

theorem example_stats : Statistics 2 examplePoly := by
  intro σ
  rw [examplePoly,map_mul,map_pow,Delta_rename,symmetric_peak.sym,mul_pow,mul_assoc]

theorem example_grade : IsHomogeneous examplePoly 35 :=
  (Delta_grade 5 (2-1)).mul symmetric_peak.grade

theorem example_raised : globalRaise examplePoly = 0 := by
  rw [examplePoly,globalRaise_mul,Delta_raising,symmetric_peak.raised,zero_mul,mul_zero,add_zero]

end FQHEResearch.JainA09Graph
