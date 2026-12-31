import FQHEResearch.StaticD04D06PairContactBinding
import FQHEResearch.StaticD05ActualJointFeasibleTensor
import FQHEResearch.StaticD05ReverseClusterCoefficientSlice
import FQHEResearch.StaticD05ReverseClusterSliceWave
import FQHEResearch.StaticD04SlotWindow
import FQHEResearch.StaticD05PairCenterChart
import FQHEResearch.StaticD05JointFiveProject

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem delta_top_coeff (d : ℕ) : coeff (Finsupp.single (1:Fin 2) d) (delta^d)=1 := by
  have h : zeroSlot (0:Fin 2) delta=X 1 := by
    simp [delta,JainDifferencePrime.difference]
  have hm : (Finsupp.single (1:Fin 2) d) 0≤0 := by simp
  have he : coeff (Finsupp.single (1:Fin 2) d) (zeroSlot 0 (delta^d)) =
      coeff (Finsupp.single (1:Fin 2) d) (delta^d) := by
    rw [zero_slot_eq_window,slot_window_coeff,if_pos hm]
  rw [← he,map_pow,h,X_pow_eq_monomial,coeff_monomial]
  simp

def d06ReadPattern : StaticD06.I → Pattern 2
  | 0 => ![false,false]
  | 1 => ![false,true]
  | 2 => ![true,true]

def d06ReadFactor : StaticD06.I → ℂ := ![1,2,-1]

def d06ReadIndex (d : ℕ) (i : StaticD06.I) : Index 2 :=
  Finsupp.single 1 (d+i.val)

def d06Read (d : ℕ) (i : StaticD06.I) (F : Wave 2) : ℂ :=
  d06ReadFactor i * coeff (d06ReadIndex d i) (F (d06ReadPattern i))

theorem d06_read_basis (d : ℕ) (i : StaticD06.I) (z : StaticD06.C3) :
    d06Read d i (d06PairBasisWave d z)=z i := by
  have hb : bars (d06ReadPattern i)=i.val := by fin_cases i <;> decide
  unfold d06Read
  simp only [d06PairBasisWave,hb,d06ReadIndex,coeff_C_mul,delta_top_coeff,mul_one]
  fin_cases i <;> simp [d06ReadPattern,d06ReadFactor,StaticD06.insertSpin,smul_eq_mul] <;> ring

theorem d06_pair_basis_reconstruct {p d : ℕ} (hpar : d%2=(p-1)%2)
    {F : Wave 2} (hF : F∈actualLocalSpace 1 p d) :
    F=d06PairBasisWave d (fun i=>d06Read d i F) := by
  obtain ⟨z,rfl⟩:=d06_pair_basis_span hpar hF
  simp only [d06_read_basis]

private theorem d06_cluster_exponent_flip_eq {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) :
    clusterExponent (flipClusterEquiv r) v u=clusterExponent r u v := by
  ext k
  obtain ⟨z,rfl⟩ := r.surjective k
  cases z with
  | inl k =>
    change clusterExponent (flipClusterEquiv r) v u (clusterRight (flipClusterEquiv r) k)=
      clusterExponent r u v (clusterLeft r k)
    exact (clusterExponent_right (flipClusterEquiv r) v u k).trans (clusterExponent_left r u v k).symm
  | inr k =>
    change clusterExponent (flipClusterEquiv r) v u (clusterLeft (flipClusterEquiv r) k)=
      clusterExponent r u v (clusterRight r k)
    exact (clusterExponent_left (flipClusterEquiv r) v u k).trans (clusterExponent_right r u v k).symm

theorem cluster_reverse_coeff (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (u v : Index 2)
    (a b : Pattern 2) (F : Wave 4) :
    coeff u (clusterSliceWave r v b F a)=
      coeff v (clusterSliceWave (flipClusterEquiv r) u a F b) := by
  simp only [clusterSliceWave,cluster_right_slice_coeff,d06_cluster_exponent_flip_eq]
  congr 2
  apply cluster_pattern_ext r
  · funext k
    change clusterPattern r a b (clusterLeft r k)=
      clusterPattern (flipClusterEquiv r) b a (clusterRight (flipClusterEquiv r) k)
    exact (clusterPattern_left r a b k).trans (clusterPattern_right (flipClusterEquiv r) b a k).symm
  · funext k
    change clusterPattern r a b (clusterRight r k)=
      clusterPattern (flipClusterEquiv r) b a (clusterLeft (flipClusterEquiv r) k)
    exact (clusterPattern_right r a b k).trans (clusterPattern_left (flipClusterEquiv r) b a k).symm

def d06RightExtract (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (d : ℕ) (F : Wave 4)
    (i : StaticD06.I) : Wave 2 :=
  d06ReadFactor i • clusterSliceWave (flipClusterEquiv r) (d06ReadIndex d i) (d06ReadPattern i) F

theorem d06_right_extract_coeff (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (d : ℕ) (F : Wave 4)
    (i : StaticD06.I) (v : Index 2) (b : Pattern 2) :
    coeff v (d06RightExtract r d F i b)=d06Read d i (clusterSliceWave r v b F) := by
  unfold d06RightExtract d06Read
  rw [Pi.smul_apply,coeff_smul,smul_eq_mul,cluster_reverse_coeff,flip_cluster_twice]

end
end FQHEResearch.StaticD05.ChartBinding
