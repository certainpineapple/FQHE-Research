import FQHEResearch.StaticD04D06TensorRead
import FQHEResearch.StaticD04D06TensorBasis

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem d06_tensor_extract_left {p d e : ℕ} (hd : d%2=(p-1)%2) (hp : 1≤p)
    (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) {f : P 4} {F : Wave 4}
    (hF : F∈jointRelativeLifts r (p-1) d e f) :
    F=∑ i,clusterTensorLift r (d06PairColumn d i) (d06RightExtract r d F i) := by
  let G : Wave 4 := ∑ i,clusterTensorLift r (d06PairColumn d i) (d06RightExtract r d F i)
  change F=G
  funext b
  apply cluster_right_slice_ext r
  intro v
  let a := b∘clusterLeft r
  let w := b∘clusterRight r
  have hb : clusterPattern r a w=b := by
    apply cluster_pattern_ext r
    · funext k; exact clusterPattern_left r _ _ k
    · funext k; exact clusterPattern_right r _ _ k
  change clusterRightSlice r v (F b)=clusterRightSlice r v (G b)
  rw [← hb]
  change clusterSliceWave r v w F a=clusterSliceWave r v w G a
  have hloc : clusterSliceWave r v w F∈actualLocalSpace 1 p d := by
    simpa only [Nat.sub_add_cancel hp] using hF.2.1 v w
  have hrec := d06_pair_basis_reconstruct hd hloc
  have hsum : clusterSliceWave r v w G =
      ∑ i,coeff v (d06RightExtract r d F i w) • d06PairColumn d i := by
    change sliceWaveLinear r v w G=_
    unfold G
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _=>cluster_tensor_slice_wave r v w _ _
  rw [hsum]
  rw [d06_pair_basis_linear] at hrec
  simpa only [d06_right_extract_coeff,Pi.smul_apply,Finset.sum_apply] using congrFun hrec a

theorem d06_tensor_spans {p d e : ℕ} (hd : d%2=(p-1)%2) (he : e%2=(p-1)%2)
    (hp : 1≤p) (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) {f : P 4} {F : Wave 4}
    (hF : F∈jointRelativeLifts r (p-1) d e f) :
    ∃ Z : StaticD06.C9,F=d06TensorWave r d e Z := by
  have hleft := d06_tensor_extract_left hd hp r hF
  have hloc (i : StaticD06.I) : d06RightExtract r d F i∈actualLocalSpace 1 p e := by
    unfold d06RightExtract
    apply Submodule.smul_mem
    simpa only [Nat.sub_add_cancel hp] using hF.2.2 (d06ReadIndex d i) (d06ReadPattern i)
  let Z : StaticD06.C9 := fun i j=>d06Read e j (d06RightExtract r d F i)
  refine ⟨Z,hleft.trans ?_⟩
  have hrec (i : StaticD06.I) : d06RightExtract r d F i =
      ∑ j,Z i j • d06PairColumn e j := by
    rw [d06_pair_basis_reconstruct he (hloc i),d06_pair_basis_linear]
  unfold d06TensorWave
  funext b
  simp only [hrec,d06_pair_basis_linear,Finset.sum_apply,clusterTensorLift,
    Pi.smul_apply,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>?_
  rw [mul_smul_comm,smul_mul_assoc]

end
end FQHEResearch.StaticD05.ChartBinding
