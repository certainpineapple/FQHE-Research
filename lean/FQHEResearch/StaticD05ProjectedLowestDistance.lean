import FQHEResearch.StaticD05JointFiveProjectEnergy
import FQHEResearch.StaticD05BidegreeFixedProductNorm

/-! Lowest-component difference norm is nonincreasing under each
physical projection. For arbitrary waves near a product of local
relative character eigenstates, the projected lowest stays as near. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial JainA08Orbit
open scoped StaticD04
noncomputable section
variable {a b s : ℕ}

theorem embedded_average_lowest_norm_le (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ) (F : Wave s) :
    ‖embeddedSignedAverage r p F (fun _=>false)‖≤‖F (fun _=>false)‖ := by
  unfold embeddedSignedAverage
  simp only [Pi.smul_apply,Finset.sum_apply,relabelWave,Function.comp_def,norm_smul]
  have hN : (Fintype.card (Equiv.Perm (Fin a)):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [norm_inv,Complex.norm_natCast]
  calc
    _ ≤ ((Fintype.card (Equiv.Perm (Fin a)):ℝ)⁻¹)*
        ∑ σ : Equiv.Perm (Fin a),‖character p σ • rename (clusterPerm r σ) (F (fun _=>false))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
      simp only [norm_smul,physical_character_norm,one_mul,relabel_fischer_norm,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      rw [← mul_assoc,inv_mul_cancel₀ hN,one_mul]

theorem embedded_average_lowest_dist_le (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ)
    (F H : Wave s) (hH : embeddedSignedAverage r p H (fun _=>false)=H (fun _=>false)) :
    ‖embeddedSignedAverage r p F (fun _=>false)-H (fun _=>false)‖≤
      ‖F (fun _=>false)-H (fun _=>false)‖ := by
  have he : embeddedSignedAverage r p (F-H)=embeddedSignedAverage r p F-embeddedSignedAverage r p H :=
    (embeddedAverageLinear r p).map_sub F H
  simpa only [he,Pi.sub_apply,hH] using embedded_average_lowest_norm_le r p (F-H)

theorem embedded_com_lowest_dist_le (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Axis a) (hu : dot u u=1) (F H : Wave s)
    (hH : embeddedCOMProject r u H (fun _=>false)=H (fun _=>false)) :
    ‖embeddedCOMProject r u F (fun _=>false)-H (fun _=>false)‖≤
      ‖F (fun _=>false)-H (fun _=>false)‖ := by
  have hH' : axisVacuum (clusterAxis r u) (H (fun _=>false))=H (fun _=>false) := hH
  change ‖axisVacuum (clusterAxis r u) (F (fun _=>false))-H (fun _=>false)‖≤_
  have he : ‖axisVacuum (clusterAxis r u) (F (fun _=>false)-H (fun _=>false))‖≤
      ‖F (fun _=>false)-H (fun _=>false)‖ := by
    rw [← axisOccupiedProject_zero]
    exact axisOccupiedProject_norm_le _ ((cluster_axis_dot r u u).trans hu) 0 _
  simpa only [map_sub,hH'] using he

theorem cluster_degree_lowest_dist_le (r : Fin a ⊕ Fin b ≃ Fin s) (e : ℕ)
    (F H : Wave s)
    (hH : clusterDegreeProject r e H (fun _=>false)=H (fun _=>false)) :
    ‖clusterDegreeProject r e F (fun _=>false)-H (fun _=>false)‖≤
      ‖F (fun _=>false)-H (fun _=>false)‖ := by
  have hbar : bars (fun _ : Fin b=>false)=0 := by simp [bars]
  have he (G : Wave s) : clusterDegreeProject r e G (fun _=>false)=
      clusterDegreePart r e (G (fun _=>false)) := by
    unfold clusterDegreeProject
    rw [show ((fun _ : Fin s=>false) ∘ clusterRight r)=(fun _=>false) from rfl,hbar,add_zero]
  have hsub := (clusterDegreePartLinear r e).map_sub (F (fun _=>false)) (H (fun _=>false))
  change clusterDegreePart r e (F (fun _=>false)-H (fun _=>false)) =
    clusterDegreePart r e (F (fun _=>false))-clusterDegreePart r e (H (fun _=>false)) at hsub
  rw [he] at hH ⊢
  simpa only [hsub,hH] using cluster_degree_part_norm_le r e (F (fun _=>false)-H (fun _=>false))

end
end FQHEResearch.StaticD05
