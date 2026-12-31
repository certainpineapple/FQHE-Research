import FQHEResearch.StaticD04AllOrderOccupied
import FQHEResearch.StaticD05SingleAxisContactContraction
import FQHEResearch.StaticD05RelativeUniformVacuum
import FQHEResearch.StaticD05EmbeddedAverageCOMComm

/-! Removing the uniform COM oscillator preserves the prescribed
relative input and exchange statistics, and cannot increase ANY
physical contact order. Thus no spurious restriction of Schur minima. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

theorem occupied_internal_contact_le_all {i j : Fin s} (hne : i≠j)
    {v : Axis s} (hu : dot v v=1) (hv : v i=v j) (p n : ℕ) (F : Wave s) :
    contact i j p (occupiedWave v n F)≤contact i j p F := by
  simp only [all_contact_mass hne,Four.mass]
  refine Finset.sum_le_sum fun a _=>?_
  rw [← occupied_all_weighted_row hne hu hv]
  exact pow_le_pow_left₀ (norm_nonneg _) (axisOccupiedProject_norm_le _
    ((pair_axis_image_dot hne v).trans hu) n _) 2

def uniformCOMProject (v : Axis s) (F : Wave s) : Wave s :=
  fun b=>axisVacuum v (F b)

theorem uniform_com_contact_le {i j : Fin s} (hne : i≠j)
    (v : Axis s) (hu : dot v v=1) (hc : ∀ i j,v i=v j) (p : ℕ) (F : Wave s) :
    contact i j p (uniformCOMProject v F)≤contact i j p F := by
  have he : uniformCOMProject v F=occupiedWave v 0 F := by
    funext b
    exact (axisOccupiedProject_zero _ _).symm
  rw [he]
  exact occupied_internal_contact_le_all hne hu (hc i j) p 0 F

theorem uniform_com_stats {n l : ℕ} (v : Axis (n+1))
    (hc : ∀ i j,v i=v j) {F : Wave (n+1)} (hF : Statistics l F) :
    Statistics l (uniformCOMProject v F) := by
  intro i j hne b
  unfold uniformCOMProject
  rw [← invariant_axis_vacuum_rename v (Equiv.swap i j) (fun _=>hc _ _),
    hF i j hne,map_mul,map_pow,map_neg,map_one]

theorem uniform_com_input {d : ℕ} (v : Axis s) (hu : dot v v=1)
    (hc : ∀ i j,v i=v j) {x : P s} (hx : Relative s d x)
    {F : Wave s} (hF : F (fun _=>false)=x) :
    uniformCOMProject v F (fun _=>false)=x := by
  unfold uniformCOMProject
  rw [hF]
  have hzero : lower v x=0 := by
    simpa using relative_cluster_vacuum hx (id : Fin s→Fin s) v hc
  exact axisVacuum_of_lower_zero v hu hzero

theorem uniform_com_relative {d : ℕ} (v : Axis s) (hu : dot v v=1)
    (hc : ∀ i j,v i=v j) {F : Wave s} (hF : Degree d F) :
    ∀ b,Relative s (d+bars b) (uniformCOMProject v F b) :=
  fun b=>axisVacuum_relative v hu hc (hF b)

end
end FQHEResearch.StaticD05
