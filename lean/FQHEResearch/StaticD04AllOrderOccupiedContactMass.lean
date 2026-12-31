import FQHEResearch.StaticD04AllOrderOccupied
import FQHEResearch.StaticD04AllOrderSharpOverlap
import FQHEResearch.StaticD04AxisProjectionGram

/-! Full D.20 lower bound for arbitrary unknown physical lifts.
The actual all-order internal rows commute with the occupation
projections and have residual degree D=M+s, exactly original. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def allWeightedDegree {p : ℕ} (i j : Fin s) (M : ℕ)
    (z : Pattern s × (StaticD01.Order p × Fin 3)) : ℕ :=
  if z.1 i=false ∧ z.1 j=false ∧ (z.2.1.val.1.val+z.2.1.val.2.val+1)%2=p%2 then
    allJetDegree M z.2.1.val.1.val z.2.1.val.2.val z.1 z.2.2 else 0

theorem all_weighted_degree_le {p : ℕ} {i j : Fin s} (hne : i≠j) (M : ℕ)
    (z : Pattern s × (StaticD01.Order p × Fin 3)) :
    allWeightedDegree i j M z≤M+s := by
  unfold allWeightedDegree
  split_ifs with h
  · exact all_jet_degree_le hne _ _ _ _ h.1 h.2.1 _
  · omega

theorem all_weighted_row_grade {p M : ℕ} {i j : Fin s} (hne : i≠j)
    {f : P s} {F : Wave s} (hF : F∈Lifts M f)
    (z : Pattern s × (StaticD01.Order p × Fin 3)) :
    (allWeightedRow p i j z F).IsHomogeneous (allWeightedDegree i j M z) := by
  unfold allWeightedDegree allWeightedRow
  split_ifs with h
  · rw [LinearMap.smul_apply,← C_mul']
    simpa only [zero_add] using (isHomogeneous_C (Fin s) _).mul
      (all_jet_row_grade hne hF _ _ z.1 h.1 h.2.1 z.2.2)
  · simpa using (isHomogeneous_zero (Fin s) ℂ 0)

theorem occupied_all_internal_contact_mass {I : Type*} [Fintype I]
    {p M n : ℕ} {i j : Fin s} (hne : i≠j) (hn : M+s≤n)
    (A : I→Axis s) (hu : ∀ a,dot (A a) (A a)=1)
    (hint : ∀ a,A a i=A a j) (hpair : ∀ a b,a≠b→|dot (A a) (A b)|≤(2/3:ℝ))
    {x : P s} {F : Wave s} (hF : F∈Lifts (n+M) x) :
    (∑ a : I,contact i j p (occupiedWave (A a) n F)) ≤
      (1+(Fintype.card I:ℝ)*eta (2/3:ℝ) (M+s) n)*contact i j p F := by
  simp only [all_contact_mass hne,Four.mass]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _=>?_
  have he (a : I) := occupied_all_weighted_row hne (hu a) (hint a) p n F z
  simp only [← he]
  have hd : allWeightedDegree i j (n+M) z-n≤M+s := by
    have H := all_weighted_degree_le hne (n+M) z
    omega
  exact axisOccupiedProject_mass (fun a=>pairAxisImage i j (A a))
    (fun a=>(pair_axis_image_dot hne _).trans (hu a))
    (by norm_num) (fun a b hab=>by rw [pair_axis_image_dot_cross hne]; exact hpair a b hab)
    hd hn (all_weighted_row_grade hne hF z)

end
end FQHEResearch.StaticD05
