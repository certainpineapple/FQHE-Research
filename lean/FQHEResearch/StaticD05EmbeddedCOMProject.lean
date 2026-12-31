import FQHEResearch.StaticD05EmbeddedClusterAxis
import FQHEResearch.StaticD05SingleAxisContactContraction
import FQHEResearch.StaticD05AxisOccupiedCenterTransport

/-! Actual embedded local COM vacuum acts on the genuine local
spectator slices and is a simultaneous contraction on both
internal physical cluster edge sets. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

theorem cluster_axis_vacuum_left (r : Fin a ⊕ Fin b ≃ Fin s) (ctr : Axis a)
    (f : P a) :
    axisVacuum (clusterAxis r ctr) (rename (clusterLeft r) f)=
      rename (clusterLeft r) (axisVacuum ctr f) := by
  have H : (axisVacuum (clusterAxis r ctr)).comp (rename (clusterLeft r)).toRingHom=
      (rename (clusterLeft r)).toRingHom.comp (axisVacuum ctr) := by
    apply ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro i
      change axisVacuum (clusterAxis r ctr) (rename (clusterLeft r) (X i))=
        rename (clusterLeft r) (axisVacuum ctr (X i))
      rw [rename_X,axisVacuum_X,axisVacuum_X,clusterAxis_left,cluster_axis_linear,
        map_sub,map_mul,rename_C,rename_X]
  exact DFunLike.congr_fun H f

theorem cluster_axis_vacuum_right (r : Fin a ⊕ Fin b ≃ Fin s) (ctr : Axis a)
    (g : P b) :
    axisVacuum (clusterAxis r ctr) (rename (clusterRight r) g)=rename (clusterRight r) g := by
  have H : (axisVacuum (clusterAxis r ctr)).comp (rename (clusterRight r)).toRingHom=
      (rename (clusterRight r)).toRingHom := by
    apply ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro j
      change axisVacuum (clusterAxis r ctr) (rename (clusterRight r) (X j))=
        rename (clusterRight r) (X j)
      rw [rename_X,axisVacuum_X,clusterAxis_right]
      simp
  exact DFunLike.congr_fun H g

theorem cluster_axis_vacuum_slice (r : Fin a ⊕ Fin b ≃ Fin s) (ctr : Axis a)
    (v : Index b) (f : P s) :
    clusterRightSlice r v (axisVacuum (clusterAxis r ctr) f)=axisVacuum ctr (clusterRightSlice r v f) :=
  cluster_right_slice_transport r _ _ (cluster_axis_vacuum_left r ctr)
    (cluster_axis_vacuum_right r ctr) v f

def embeddedCOMProject (r : Fin a ⊕ Fin b ≃ Fin s) (ctr : Axis a) (F : Wave s) : Wave s :=
  fun z=>axisVacuum (clusterAxis r ctr) (F z)

theorem embedded_com_slice (r : Fin a ⊕ Fin b ≃ Fin s) (ctr : Axis a)
    (v : Index b) (w : Pattern b) (F : Wave s) :
    clusterSliceWave r v w (embeddedCOMProject r ctr F)=
      fun u=>axisVacuum ctr (clusterSliceWave r v w F u) := by
  funext u
  exact cluster_axis_vacuum_slice r ctr v (F (clusterPattern r u w))

theorem embedded_com_degree (r : Fin a ⊕ Fin b ≃ Fin s) (ctr : Axis a)
    {d : ℕ} {F : Wave s} (hF : Degree d F) : Degree d (embeddedCOMProject r ctr F) :=
  fun z=>axisVacuum_grade _ (hF z)

theorem embedded_com_left_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    (ctr : Axis a) (hc : dot ctr ctr=1) (hconst : ∀ i j,ctr i=ctr j)
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin a} (hne : i≠j) (F : Wave s) :
    contact (clusterLeft r i) (clusterLeft r j) p (embeddedCOMProject r ctr F)≤
      contact (clusterLeft r i) (clusterLeft r j) p F := by
  have he : embeddedCOMProject r ctr F=occupiedWave (clusterAxis r ctr) 0 F := by
    funext z
    exact (axisOccupiedProject_zero _ (F z)).symm
  have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  rw [he]
  exact occupied_internal_contact_le hp (fun h=>hne (hinj h))
    ((cluster_axis_dot r ctr ctr).trans hc) (by simpa using hconst i j) 0 F

theorem embedded_com_right_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    (ctr : Axis a) (hc : dot ctr ctr=1)
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin b} (hne : i≠j) (F : Wave s) :
    contact (clusterRight r i) (clusterRight r j) p (embeddedCOMProject r ctr F)≤
      contact (clusterRight r i) (clusterRight r j) p F := by
  have he : embeddedCOMProject r ctr F=occupiedWave (clusterAxis r ctr) 0 F := by
    funext z
    exact (axisOccupiedProject_zero _ (F z)).symm
  have hinj : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  rw [he]
  exact occupied_internal_contact_le hp (fun h=>hne (hinj h))
    ((cluster_axis_dot r ctr ctr).trans hc) (by simp) 0 F

end
end FQHEResearch.StaticD05
