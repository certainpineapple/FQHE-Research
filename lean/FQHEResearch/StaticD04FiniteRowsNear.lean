import FQHEResearch.StaticD04NearSemidefiniteFiber

namespace FQHEResearch.StaticD05
open StaticD03.Plane
open scoped StaticD04
noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem finite_rows_near_minimum (L : E→ₗ[ℂ] W) (R : ι→E→ₗ[ℂ] P n)
    (x : W) (hx : x∈LinearMap.range L) {m ε : ℝ} (hε : 0<ε)
    (hm : ∀ y,L y=x→m≤∑ k,‖R k y‖^2) :
    ∃ δ : ℝ,0<δ ∧ ∀ y:E,‖L y-x‖<δ→m-ε<∑ k,‖R k y‖^2 := by
  let q : E→ℝ:=fun y=>∑ k,‖R k y‖^2
  have hr (k : ι) : Continuous (fun y : E => R k y) :=
    LinearMap.continuous_of_finiteDimensional (R k)
  have hc : Continuous q := by
    change Continuous (fun y : E => ∑ k : ι, ‖R k y‖^2)
    exact continuous_finset_sum _ (fun k _=> (hr k).norm.pow 2)
  have hn (y:E) : 0≤q y:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hz : q 0=0:=by simp [q]
  have ht (y z:E) : Real.sqrt (q (y+z))≤Real.sqrt (q y)+Real.sqrt (q z) :=
    rowMass_sqrt_triangle (fun k F=>R k F) (fun k u v=>map_add _ _ _) y z
  exact near_semidefinite_fiber L q hc hn hz ht x hx hm hε

/-- Specializing through the submodule avoids repeated reducible expansion
of the concrete intersection defining the physical joint space. -/
theorem finite_rows_near_submodule (S : Submodule ℂ E)
    (L : S→ₗ[ℂ] W) (R : ι→S→ₗ[ℂ] P n)
    (x : W) (hx : x∈LinearMap.range L) {m ε : ℝ} (hε : 0<ε)
    (hm : ∀ y,L y=x→m≤∑ k,‖R k y‖^2) :
    ∃ δ : ℝ,0<δ ∧ ∀ y:S,‖L y-x‖<δ→m-ε<∑ k,‖R k y‖^2 :=
  finite_rows_near_minimum L R x hx hε hm

end
end FQHEResearch.StaticD05
