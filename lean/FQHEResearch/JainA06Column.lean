import FQHEResearch.JainA06Proper

/-! §13. The three explicit nonzero columns, with their flux thresholds. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02PhysicalDelta JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA02AlgebraicZeroUpper

variable {n p M : ℕ}

def bottomFlux (p n : ℕ) := if n = 2 then 2*(p-1) else if n = 3 then 3*p-1 else 4*p
def residueDegree (n : ℕ) := if n = 2 then 0 else if n = 3 then 4 else 10

theorem residual_spec (h : 2 ≤ n) (hu : n ≤ 4) :
    SymPeak (residual n) (residueDegree n) ∧ residual n ≠ 0 ∧
    (3 ≤ n → Clusters (residual n) 3 2) ∧ (4 ≤ n → Clusters (residual n) 4 6) := by
  interval_cases n
  · have hr : globalRaise (1:P 2) = 0 := by simpa using globalRaise_C (N:=2) 1
    exact ⟨⟨fun σ => map_one _,hr,isHomogeneous_one _ _⟩,one_ne_zero,by omega,by omega⟩
  · exact ⟨graph_peak edgesFour,U4_ne,fun _ => U4_triples,by omega⟩
  · exact ⟨graph_peak edgesFive,U5_ne,fun _ => U5_triples,fun _ => U5_quads⟩

theorem column_spec (hp : 1 ≤ p) (h : 2 ≤ n) (hu : n ≤ 4) :
    column p n ≠ 0 ∧ Before p (column p n) ∧ globalRaise (column p n) = 0 ∧
    IsHomogeneous (column p n) (deficit p n) ∧ deficit p n < cutoff p (n+1) := by
  obtain ⟨hr,hne,h3,h4⟩ := residual_spec h hu
  unfold column
  refine ⟨mul_ne_zero (pow_ne_zero _ (Delta_ne _)) hne,⟨?_,?_⟩,?_,?_,?_⟩
  · intro σ
    rw [map_mul,map_pow,Delta_rename,hr.sym,mul_pow,mul_assoc]
  · intro S hS hn _ o ho
    have hd := Delta_pow_relative_order S o ho (p-1)
    have ha : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases ha with h'|h'|h'
    · apply Ideal.mul_mem_right
      simpa [h',cutoff,Nat.choose] using hd
    · have hh := relative_mul _ _ _ _ _ _ hd (h3 (by omega) S o h' ho)
      rw [h'] at hh ⊢
      norm_num [cutoff,Nat.choose] at hh ⊢
      convert hh using 2
      omega
    · have hh := relative_mul _ _ _ _ _ _ hd (h4 (by omega) S o h' ho)
      rw [h'] at hh ⊢
      norm_num [cutoff,Nat.choose] at hh ⊢
      convert hh using 2
      omega
  · rw [globalRaise_mul,Delta_raising,hr.raised,zero_mul,mul_zero,add_zero]
  · have hd : deficit p n = (n+1).choose 2*(p-1) + residueDegree n := by
      interval_cases n <;> norm_num [deficit,residueDegree,Nat.choose] <;> omega
    rw [hd]
    exact (Delta_grade n _).mul hr.grade
  · interval_cases n <;> norm_num [deficit,cutoff] <;> omega

theorem column_bound (hp : 1 ≤ p) (h : 2 ≤ n) (hu : n ≤ 4)
    (hm : bottomFlux p n ≤ M) : column p n ∈ FluxSpace n M := by
  intro i
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add_right (degreeOf_pow_le _ _ _) _).trans
  rw [Delta_coordinate_degree]
  interval_cases n <;> norm_num [bottomFlux,residual] at hm ⊢
  · have hx : degreeOf i (1:P 2) = 0 := by simpa only [map_one] using degreeOf_C (1:ℂ) i
    omega
  · have := U4_bound i; omega
  · have := U5_bound i; omega

end FQHEResearch.JainA06
