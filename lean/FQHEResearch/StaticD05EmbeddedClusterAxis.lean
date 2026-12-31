import FQHEResearch.StaticD05ReverseClusterSliceTransport
import FQHEResearch.StaticD05ActualJointSliceSpace
import FQHEResearch.StaticD04AxisOccupied

/-! Embed a genuine local guiding direction into a disjoint
cluster with zero spectator components; exact norm and polynomial
transport, with no chosen orthonormal completion. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

def clusterAxis (r : Fin a ⊕ Fin b ≃ Fin s) (v : Axis a) : Axis s :=
  fun k=>Sum.elim v (fun _=>0) (r.symm k)

@[simp] theorem clusterAxis_left (r : Fin a ⊕ Fin b ≃ Fin s) (v : Axis a) (i : Fin a) :
    clusterAxis r v (clusterLeft r i)=v i := by
  simp [clusterAxis,clusterLeft,Function.comp_def]

@[simp] theorem clusterAxis_right (r : Fin a ⊕ Fin b ≃ Fin s) (v : Axis a) (j : Fin b) :
    clusterAxis r v (clusterRight r j)=0 := by
  simp [clusterAxis,clusterRight,Function.comp_def]

theorem cluster_axis_dot (r : Fin a ⊕ Fin b ≃ Fin s) (u v : Axis a) :
    dot (clusterAxis r u) (clusterAxis r v)=dot u v := by
  unfold dot
  rw [← Equiv.sum_comp r,Fintype.sum_sum_type]
  change (∑ i,clusterAxis r u (clusterLeft r i)*clusterAxis r v (clusterLeft r i))+
    (∑ j,clusterAxis r u (clusterRight r j)*clusterAxis r v (clusterRight r j))=_
  simp

theorem cluster_axis_cross_dot (r : Fin a ⊕ Fin b ≃ Fin s) (u : Axis a) (v : Axis b) :
    dot (clusterAxis r u) (clusterAxis (flipClusterEquiv r) v)=0 := by
  unfold dot
  rw [← Equiv.sum_comp r,Fintype.sum_sum_type]
  change (∑ i,clusterAxis r u (clusterLeft r i)*
    clusterAxis (flipClusterEquiv r) v (clusterRight (flipClusterEquiv r) i))+
    (∑ j,clusterAxis r u (clusterRight r j)*
    clusterAxis (flipClusterEquiv r) v (clusterLeft (flipClusterEquiv r) j))=_
  simp

theorem cluster_axis_linear (r : Fin a ⊕ Fin b ≃ Fin s) (v : Axis a) :
    linear (clusterAxis r v)=rename (clusterLeft r) (linear v) := by
  unfold linear
  rw [← Equiv.sum_comp r,Fintype.sum_sum_type,map_sum]
  change (∑ i : Fin a,C (clusterAxis r v (clusterLeft r i):ℂ)*X (clusterLeft r i))+
    (∑ j : Fin b,C (clusterAxis r v (clusterRight r j):ℂ)*X (clusterRight r j))=_
  simp [map_mul,rename_C,rename_X]

end
end FQHEResearch.StaticD05
