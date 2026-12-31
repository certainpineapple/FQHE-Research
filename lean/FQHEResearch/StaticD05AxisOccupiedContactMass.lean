import FQHEResearch.StaticD05AxisOccupiedContactRow
import FQHEResearch.StaticD05ActualInternalRowOverlap
import FQHEResearch.StaticD04AxisProjectionGram

/-! D.20 contact Gram upper bound on the extracted masses of EVERY
common physical lift, on an arbitrary family of internal partitions. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

theorem weighted_pair_row_grade {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) {M : ℕ} {x : P s} {F : Wave s} (hF : F∈Lifts M x)
    (a : Pattern s × Fin 4) :
    (weightedPairRow p i j F a).IsHomogeneous (actualPairRowDegree p M a.1 a.2) := by
  unfold weightedPairRow
  split_ifs with h
  · simpa only [zero_add] using (isHomogeneous_C (Fin s) _).mul
      (actual_pair_row_grade hp hne hF a.1 h.1 h.2 a.2)
  · exact isHomogeneous_zero _ _ _

theorem occupied_internal_contact_mass {I : Type*} [Fintype I]
    {p M n : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2) (hne : i ≠ j)
    (hn : M+s+2≤n) (A : I→Axis s) (hu : ∀ a,dot (A a) (A a)=1)
    (hint : ∀ a,A a i=A a j) (hpair : ∀ a b,a≠b → |dot (A a) (A b)|≤(2/3:ℝ))
    {x : P s} {F : Wave s} (hF : F∈Lifts (n+M) x) :
    (∑ a : I,contact i j p (occupiedWave (A a) n F)) ≤
      (1+(Fintype.card I:ℝ)*eta (2/3:ℝ) (M+s+2) n)*contact i j p F := by
  simp only [contact_weighted_mass hp hne,Four.mass]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have he (a : I) := occupied_weighted_pair_row hne (hu a) (hint a) p n F b
  simp only [← he]
  have hd : actualPairRowDegree p (n+M) b.1 b.2-n≤M+s+2 := by
    have h := actual_pair_row_degree_le p (n+M) b.1 b.2
    omega
  exact axisOccupiedProject_mass (fun a=>pairAxisImage i j (A a))
    (fun a=>(pair_axis_image_dot hne _).trans (hu a))
    (by norm_num) (fun a c hac=>by rw [pair_axis_image_dot_cross hne]; exact hpair a c hac)
    hd hn (weighted_pair_row_grade hp hne hF b)

end
end FQHEResearch.StaticD05
