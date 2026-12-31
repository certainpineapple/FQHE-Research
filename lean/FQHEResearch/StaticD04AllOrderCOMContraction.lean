import FQHEResearch.StaticD04AllOrderOccupied
import FQHEResearch.StaticD05EmbeddedCOMProject

/-! Exact contraction for all original interaction orders under
the embedded COM projection. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {a b s : ℕ}

theorem occupied_all_internal_contact_le {p : ℕ} {i j : Fin s}
    (hne : i≠j) {v : Axis s} (hu : dot v v=1) (hv : v i=v j) (n : ℕ) (F : Wave s) :
    contact i j p (occupiedWave v n F)≤contact i j p F := by
  simp only [all_contact_mass hne,Four.mass]
  refine Finset.sum_le_sum fun z _=>?_
  rw [← occupied_all_weighted_row hne hu hv]
  exact pow_le_pow_left₀ (norm_nonneg _) (axisOccupiedProject_norm_le
    _ ((pair_axis_image_dot hne v).trans hu) n _) 2

theorem embedded_com_left_all_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    (ctr : Axis a) (hc : dot ctr ctr=1) (hconst : ∀ i j,ctr i=ctr j)
    {p : ℕ} {i j : Fin a} (hne : i≠j) (F : Wave s) :
    contact (clusterLeft r i) (clusterLeft r j) p (embeddedCOMProject r ctr F)≤
      contact (clusterLeft r i) (clusterLeft r j) p F := by
  have he : embeddedCOMProject r ctr F=occupiedWave (clusterAxis r ctr) 0 F := by
    funext z
    exact (axisOccupiedProject_zero _ (F z)).symm
  have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  rw [he]
  exact occupied_all_internal_contact_le (fun h=>hne (hinj h))
    ((cluster_axis_dot r ctr ctr).trans hc) (by simpa using hconst i j) 0 F

theorem embedded_com_right_all_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    (ctr : Axis a) (hc : dot ctr ctr=1)
    {p : ℕ} {i j : Fin b} (hne : i≠j) (F : Wave s) :
    contact (clusterRight r i) (clusterRight r j) p (embeddedCOMProject r ctr F)≤
      contact (clusterRight r i) (clusterRight r j) p F := by
  have he : embeddedCOMProject r ctr F=occupiedWave (clusterAxis r ctr) 0 F := by
    funext z
    exact (axisOccupiedProject_zero _ (F z)).symm
  have hinj : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  rw [he]
  exact occupied_all_internal_contact_le (fun h=>hne (hinj h))
    ((cluster_axis_dot r ctr ctr).trans hc) (by simp) 0 F

end
end FQHEResearch.StaticD05
