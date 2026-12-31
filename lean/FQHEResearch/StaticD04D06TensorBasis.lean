import FQHEResearch.StaticD04ChartExactRelativeJointMinimum
import FQHEResearch.StaticD04D06PairContactBinding
import FQHEResearch.StaticD06Gram

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def d06PairColumn (d : ℕ) (i : StaticD06.I) : Wave 2 :=
  d06PairBasisWave d (fun k=>if k=i then 1 else 0)

theorem d06_pair_basis_linear (d : ℕ) (z : StaticD06.C3) :
    d06PairBasisWave d z=∑ i,z i • d06PairColumn d i := by
  funext b
  cases h0 : b 0 <;> cases h1 : b 1 <;>
    simp [d06PairBasisWave,d06PairColumn,StaticD06.insertSpin,Fin.sum_univ_three,
      h0,h1,Pi.smul_apply,C_mul',smul_smul] <;> ring

def d06TensorWave (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (d e : ℕ)
    (Z : StaticD06.C9) : Wave 4 :=
  ∑ j,clusterTensorLift r (d06PairBasisWave d (fun i=>Z i j)) (d06PairColumn e j)

theorem d06_pair_column_local {p d : ℕ} (hpar : d%2=(p-1)%2) (i : StaticD06.I) :
    d06PairColumn d i∈actualLocalSpace 1 p d :=
  ⟨d06_pair_basis_stats hpar _,d06_pair_basis_relative _ _⟩

theorem d06_pair_local {p d : ℕ} (hpar : d%2=(p-1)%2) (z : StaticD06.C3) :
    d06PairBasisWave d z∈actualLocalSpace 1 p d :=
  ⟨d06_pair_basis_stats hpar _,d06_pair_basis_relative _ _⟩

theorem d06_tensor_relative {p d e : ℕ} (hd : d%2=(p-1)%2) (he : e%2=(p-1)%2)
    (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Z : StaticD06.C9) :
    d06TensorWave r d e Z∈jointRelativeLifts r (p-1) d e
      (rename (clusterLeft r) (C (Z 0 0)*delta^d)*rename (clusterRight r) (delta^e)) := by
  refine ⟨?_,?_⟩
  · unfold d06TensorWave clusterTensorLift
    simp only [Finset.sum_apply,d06_pair_basis_lowest]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [d06PairColumn,d06_pair_basis_lowest]
    · intro j _ hj
      simp [d06PairColumn,d06_pair_basis_lowest,hj.symm]
  · unfold d06TensorWave
    exact tensor_slice_relative_sum Finset.univ r _ _
      (fun i _=>d06_pair_local (p:=(p-1)+1) (by simpa using hd) (fun k=>Z k i))
      (fun i _=>d06_pair_column_local (p:=(p-1)+1) (by simpa using he) i)

end
end FQHEResearch.StaticD05.ChartBinding
