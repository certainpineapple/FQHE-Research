import FQHEResearch.StaticD04D06PairMinimumBinding

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem d06_tensor_fixed_input {p d e : ℕ} (hp : 1≤p)
    (hd : d%2=(p-1)%2) (he : e%2=(p-1)%2)
    (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Z : StaticD06.C9) :
    d06TensorWave r d e Z∈jointRelativeLifts r (p-1) d e
      (rename (clusterLeft r) (normalizedDimer d)*rename (clusterRight r) (normalizedDimer e)) ↔
      Z 0 0=d06NormCoeff d*d06NormCoeff e := by
  have H:=d06_tensor_relative hd he r Z
  let W : P 4 := rename (clusterLeft r) (delta^d)*rename (clusterRight r) (delta^e)
  letI : NoZeroDivisors (P 2) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 2
  letI : NoZeroDivisors (P 4) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 4
  have hW : W≠0 := by
    apply norm_ne_zero_iff.mp
    unfold W
    rw [StaticD05.Sector.cluster_tensor_norm]
    exact mul_ne_zero (norm_ne_zero_iff.mpr (pow_ne_zero _ delta_ne)) (norm_ne_zero_iff.mpr (pow_ne_zero _ delta_ne))
  have hlow : d06TensorWave r d e Z (fun _=>false)=C (Z 0 0)*W := by
    rw [H.1,map_mul,rename_C]
    unfold W
    ring
  have hnorm : rename (clusterLeft r) (normalizedDimer d)*rename (clusterRight r) (normalizedDimer e)=
      C (d06NormCoeff d*d06NormCoeff e)*W := by
    unfold normalizedDimer d06NormCoeff W
    simp only [map_mul,rename_C]
    ring
  constructor
  · intro hF
    have heq:=hF.1
    rw [hlow,hnorm] at heq
    have hc : C (Z 0 0)=C (d06NormCoeff d*d06NormCoeff e) := mul_right_cancel₀ hW heq
    simpa only [coeff_C,if_pos rfl] using congrArg (coeff (0:Index 4)) hc
  · intro hz
    refine ⟨?_,H.2⟩
    rw [hlow,hnorm,hz]

theorem d06_tensor_normalized_minimum {p d e : ℕ} (hp : 1≤p) (hd : d<p) (he : e<p)
    (hpar : d%2=(p-1)%2) (hpar' : e%2=(p-1)%2)
    (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) :
    minimum (jointPhysicalEnergy r p)
      (jointRelativeLifts r (p-1) d e
        (rename (clusterLeft r) (normalizedDimer d)*rename (clusterRight r) (normalizedDimer e))) =
      (StaticD06.oscillatorWeight 1 d:ℝ)*(StaticD06.oscillatorWeight 1 e:ℝ)*
        StaticD06.productMinimum p d e (d06NormCoeff d*d06NormCoeff e) := by
  let x:=d06NormCoeff d*d06NormCoeff e
  obtain ⟨Z,hZ,hmin⟩:=StaticD06.sides_min p d e x
  have hS := (d06_tensor_fixed_input hp hpar hpar' r Z).mpr hZ
  have hnon (F : Wave 4) : 0≤jointPhysicalEnergy r p F := by
    unfold jointPhysicalEnergy
    exact add_nonneg (Finset.sum_nonneg fun _ _=>contact_nonneg _ _ _)
      (Finset.sum_nonneg fun _ _=>contact_nonneg _ _ _)
  apply le_antisymm
  · refine (minimum_le (fun F _=>hnon F) hS).trans ?_
    rw [d06_tensor_joint_energy hd he hpar hpar',← StaticD06.parts_cost,hmin]
  · apply le_minimum ⟨_,hS⟩
    intro F hF
    obtain ⟨Y,rfl⟩:=d06_tensor_spans hpar hpar' hp r hF
    have hY := (d06_tensor_fixed_input hp hpar hpar' r Y).mp hF
    have H:=StaticD06.sides_bound p d e Y
    rw [hY,StaticD06.parts_cost] at H
    rw [d06_tensor_joint_energy hd he hpar hpar']
    exact mul_le_mul_of_nonneg_left H (by positivity)

end
end FQHEResearch.StaticD05.ChartBinding
