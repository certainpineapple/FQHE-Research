import FQHEResearch.StaticD04D06TensorEnergy

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def d06NormCoeff (d : ℕ) : ℂ := (‖delta^d‖⁻¹:ℝ)

theorem d06_norm_coeff_mass (d : ℕ) :
    (StaticD06.oscillatorWeight 1 d:ℝ)*‖d06NormCoeff d‖^2=1 := by
  letI : NoZeroDivisors (P 2) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 2
  have hn : ‖delta^d‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (pow_ne_zero _ delta_ne))
  have hweight : (StaticD06.oscillatorWeight 1 d:ℝ)=‖delta^d‖^2 := by
    rw [delta_power_norm_sq]
    simp [StaticD06.oscillatorWeight,StaticD06.lengthSq]
  rw [hweight,d06NormCoeff,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,mul_inv_cancel₀ hn]

theorem d06_pair_localEnergy (p : ℕ) (F : Wave 2) :
    localEnergy p F=contact 0 1 p F := by
  have h : (Finset.univ : Finset (StaticD01.Pair 2))={⟨(0,1),by decide⟩} := by decide +kernel
  rw [localEnergy,h,Finset.sum_singleton]

theorem d06_pair_min_attained (p d : ℕ) (z : ℂ) :
    ∃ v : StaticD06.C3,v 0=z ∧ StaticD06.jetComplex p d v=StaticD06.pairMinimum p d z := by
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,he,_⟩ := StaticD06.complex_lift
    (read:=fun y : StaticD06.Amplitude=>y 0)
    (StaticD06.active_form p d) (fun _ _=>rfl) (StaticD06.active_attained p d) z
  let v : StaticD06.C3 := fun i=>⟨a i,b i⟩
  refine ⟨v,Complex.ext ha hb,?_⟩
  rw [StaticD06.pairMinimum_eq,StaticD06.oneLow,← he,StaticD06.jetComplex,
    StaticD06.jet_active,StaticD06.jet_active,← mul_add]
  rfl

theorem d06_pair_min_bound (p d : ℕ) (v : StaticD06.C3) :
    StaticD06.pairMinimum p d (v 0)≤StaticD06.jetComplex p d v := by
  have H := StaticD06.side_bound p d 0 (StaticD06.column v)
  simpa only [StaticD06.side_column,StaticD06.column,if_pos rfl] using H

theorem d06_pair_normalized_minimum {p d : ℕ} (hp : 1≤p) (hd : d<p)
    (hpar : d%2=(p-1)%2) :
    minimum (localEnergy p) (relativeLocalLifts (p-1) d (normalizedDimer d)) =
      (StaticD06.oscillatorWeight 1 d:ℝ)*StaticD06.pairMinimum p d (d06NormCoeff d) := by
  let S := relativeLocalLifts (p-1) d (normalizedDimer d)
  have hL (z : StaticD06.C3) (hz : z 0=d06NormCoeff d) :
      d06PairBasisWave d z∈S := by
    refine ⟨⟨?_,d06_pair_basis_relative _ _⟩,d06_pair_basis_stats hpar _⟩
    rw [d06_pair_basis_lowest,hz]
    rfl
  obtain ⟨z,hz,hmin⟩:=d06_pair_min_attained p d (d06NormCoeff d)
  have hS : S.Nonempty := ⟨_,hL z hz⟩
  apply le_antisymm
  · apply (minimum_le (fun F _=>local_energy_nonneg _ F) (hL z hz)).trans
    rw [d06_pair_localEnergy,d06_pair_contact_eq hd hpar,hmin]
  · apply le_minimum hS
    intro F hF
    have hloc : F∈actualLocalSpace 1 p d := ⟨hF.2,hF.1.2⟩
    obtain ⟨v,rfl⟩:=d06_pair_basis_span hpar hloc
    have hv := hF.1.1
    rw [d06_pair_basis_lowest] at hv
    change C (v 0)*delta^d=C (d06NormCoeff d)*delta^d at hv
    letI : NoZeroDivisors (P 2) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 2
    have hC : C (v 0)=C (d06NormCoeff d) := mul_right_cancel₀ (pow_ne_zero _ delta_ne) hv
    have he : v 0=d06NormCoeff d := by
      simpa only [coeff_C,if_pos rfl] using congrArg (coeff (0:Index 2)) hC
    rw [d06_pair_localEnergy,d06_pair_contact_eq hd hpar,← he]
    exact mul_le_mul_of_nonneg_left (d06_pair_min_bound p d v) (by positivity)

end
end FQHEResearch.StaticD05.ChartBinding
