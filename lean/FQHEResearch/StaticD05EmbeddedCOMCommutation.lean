import FQHEResearch.StaticD05EmbeddedCOMProject
import FQHEResearch.StaticD05BidegreeContactContraction

/-! Exact commutation of embedded COM projections with the
joint bidegree filter; both local COM directions can be removed
simultaneously while preserving the actual fixed product. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

theorem cluster_slice_wave_ext (r : Fin a ⊕ Fin b ≃ Fin s)
    {F G : Wave s} (h : ∀ v w,clusterSliceWave r v w F=clusterSliceWave r v w G) : F=G := by
  funext z
  apply cluster_right_slice_ext r
  intro v
  have he : clusterPattern r (z∘clusterLeft r) (z∘clusterRight r)=z := by
    apply cluster_pattern_ext r
    · funext i; exact clusterPattern_left r _ _ i
    · funext j; exact clusterPattern_right r _ _ j
  have H := congrFun (h v (z∘clusterRight r)) (z∘clusterLeft r)
  change clusterRightSlice r v (F (clusterPattern r (z∘clusterLeft r) (z∘clusterRight r)))=
    clusterRightSlice r v (G (clusterPattern r (z∘clusterLeft r) (z∘clusterRight r))) at H
  rwa [he] at H

theorem embedded_com_bidegree_left_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (ctr : Axis a) (e : ℕ) (F : Wave s) :
    clusterDegreeProject r e (embeddedCOMProject r ctr F)=
      embeddedCOMProject r ctr (clusterDegreeProject r e F) := by
  apply cluster_slice_wave_ext r
  intro v w
  rw [cluster_degree_project_slice,embedded_com_slice,embedded_com_slice,cluster_degree_project_slice]
  split_ifs
  · rfl
  · funext u; simp

theorem embedded_com_bidegree_right_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (ctr : Axis b) {d e : ℕ} {F : Wave s} (hF : Degree (d+e) F) :
    clusterDegreeProject r e (embeddedCOMProject (flipClusterEquiv r) ctr F)=
      embeddedCOMProject (flipClusterEquiv r) ctr (clusterDegreeProject r e F) := by
  rw [cluster_degree_project_flip r (embedded_com_degree _ _ hF),cluster_degree_project_flip r hF]
  exact embedded_com_bidegree_left_comm _ ctr d F

theorem embedded_com_comm (r : Fin a ⊕ Fin b ≃ Fin s) (u : Axis a) (v : Axis b)
    (hu : dot u u=1) (hv : dot v v=1) (F : Wave s) :
    embeddedCOMProject (flipClusterEquiv r) v (embeddedCOMProject r u F)=
      embeddedCOMProject r u (embeddedCOMProject (flipClusterEquiv r) v F) := by
  let U := clusterAxis r u
  let V := clusterAxis (flipClusterEquiv r) v
  have hU : dot U U=1 := (cluster_axis_dot r u u).trans hu
  have hV : dot V V=1 := (cluster_axis_dot _ v v).trans hv
  have hUV : dot U V=0 := cluster_axis_cross_dot r u v
  have hVU : dot V U=0 := by
    calc
      _ = dot U V := Finset.sum_congr rfl fun _ _=>mul_comm _ _
      _ = 0 := hUV
  have hlin : axisVacuum U (linear V)=linear V := by
    apply axisVacuum_of_lower_zero U hU
    rw [lower_linear,hUV,Complex.ofReal_zero,map_zero]
  funext z
  exact axisVacuum_transport V V hV hV (axisVacuum U) hlin
    (axisVacuum_lower_comm U V hVU) (F z)

theorem embedded_com_fixed_product (r : Fin a ⊕ Fin b ≃ Fin s)
    (ctr : Axis a) (hc : dot ctr ctr=1) {f : P a} (hf : lower ctr f=0)
    (g : P b) {F : Wave s}
    (hF : F (fun _=>false)=rename (clusterLeft r) f*rename (clusterRight r) g) :
    embeddedCOMProject r ctr F (fun _=>false)=F (fun _=>false) := by
  unfold embeddedCOMProject
  rw [hF,map_mul,cluster_axis_vacuum_left,cluster_axis_vacuum_right,
    axisVacuum_of_lower_zero ctr hc hf]

end
end FQHEResearch.StaticD05
