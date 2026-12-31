import FQHEResearch.StaticD04D06TensorSpan

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def d06SpinIndex (b : Pattern 2) : StaticD06.I :=
  if b 0 then (if b 1 then 2 else 1) else (if b 1 then 1 else 0)

def d06SpinScale (b : Pattern 2) : ℂ :=
  if b 0 then (if b 1 then -1 else -(1/2:ℂ)) else (if b 1 then 1/2 else 1)

theorem d06_pair_column_pattern (d : ℕ) (i : StaticD06.I) (b : Pattern 2) :
    d06PairColumn d i b =
      if i=d06SpinIndex b then C (d06SpinScale b)*delta^(d+bars b) else 0 := by
  fin_cases i <;> cases h0 : b 0 <;> cases h1 : b 1 <;>
    simp [d06PairColumn,d06PairBasisWave,StaticD06.insertSpin,d06SpinIndex,d06SpinScale,h0,h1]

theorem d06_tensor_slice (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (d e : ℕ) (Z : StaticD06.C9)
    (v : Index 2) (b : Pattern 2) :
    clusterSliceWave r v b (d06TensorWave r d e Z)=
      coeff v (d06PairColumn e (d06SpinIndex b) b) •
        d06PairBasisWave d (fun i=>Z i (d06SpinIndex b)) := by
  change sliceWaveLinear r v b _=_
  unfold d06TensorWave
  rw [map_sum]
  have H (j : StaticD06.I) := cluster_tensor_slice_wave r v b
    (d06PairBasisWave d (fun i=>Z i j)) (d06PairColumn e j)
  simp only [show ∀ j, sliceWaveLinear r v b (clusterTensorLift r
      (d06PairBasisWave d (fun i=>Z i j)) (d06PairColumn e j))=_
      from H]
  rw [Finset.sum_eq_single_of_mem (d06SpinIndex b) (Finset.mem_univ _)]
  · intro j _ hj
    rw [d06_pair_column_pattern e j b,if_neg hj,coeff_zero,zero_smul]

theorem d06_pair_column_pattern_norm_sq (d : ℕ) (b : Pattern 2) :
    ‖d06PairColumn d (d06SpinIndex b) b‖^2 =
      ‖d06SpinScale b‖^2*((d+bars b).factorial:ℝ)*2^(d+bars b) := by
  rw [d06_pair_column_pattern,if_pos rfl,C_mul',norm_smul,mul_pow,delta_power_norm_sq]
  ring

def d06PatternEquiv : Pattern 2 ≃ Bool×Bool where
  toFun b := (b 0,b 1)
  invFun v := ![v.1,v.2]
  left_inv b := by funext k; fin_cases k <;> rfl
  right_inv v := by cases v; rfl

theorem d06_spin_metric_sum (d : ℕ) (Q : StaticD06.I→ℝ) :
    (∑ b : Pattern 2, ‖d06PairColumn d (d06SpinIndex b) b‖^2 * Q (d06SpinIndex b)) =
      (StaticD06.oscillatorWeight 1 d:ℝ)*
        ∑ k : StaticD06.I,StaticD06.G d k*Q k := by
  rw [← Equiv.sum_comp d06PatternEquiv.symm,Fintype.sum_prod_type]
  simp_rw [d06_pair_column_pattern_norm_sq]
  simp only [Fintype.sum_bool,Fin.sum_univ_three,d06PatternEquiv,Equiv.coe_fn_symm_mk,
    d06SpinIndex,d06SpinScale,bars,Fin.sum_univ_two]
  norm_num [StaticD06.oscillatorWeight,StaticD06.lengthSq,StaticD06.G,StaticD06.metric,
    Nat.factorial_succ,pow_succ,show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast <;> rfl,
    Complex.norm_real,Real.norm_eq_abs]
  push_cast
  ring

end
end FQHEResearch.StaticD05.ChartBinding
