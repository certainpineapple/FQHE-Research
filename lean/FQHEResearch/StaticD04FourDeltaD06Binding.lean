import FQHEResearch.StaticD04D06TensorMinimumBinding
import FQHEResearch.StaticD04ExactPhysicalLocalDeltas
import FQHEResearch.StaticD06Theorem
import FQHEResearch.StaticD06Bridge

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD04
open scoped StaticD04
noncomputable section

theorem d06_pair_normalization_cancel (p d : ℕ) :
    (StaticD06.oscillatorWeight 1 d:ℝ)*StaticD06.pairMinimum p d (d06NormCoeff d)=
      StaticD06.pairMinimum p d 1 := by
  rw [StaticD06.pairMinimum_eq,StaticD06.pairMinimum_eq]
  have H:=d06_norm_coeff_mass d
  calc
    _ = (StaticD06.scale p/d.factorial)*
        ((StaticD06.oscillatorWeight 1 d:ℝ)*‖d06NormCoeff d‖^2)*
        minimum (StaticD06.active p d) StaticD06.oneLow := by ring
    _ = _ := by rw [H]; simp

theorem d06_tensor_normalization_cancel (p d e : ℕ) :
    (StaticD06.oscillatorWeight 1 d:ℝ)*(StaticD06.oscillatorWeight 1 e:ℝ)*
      StaticD06.productMinimum p d e (d06NormCoeff d*d06NormCoeff e)=
      StaticD06.productMinimum p d e 1 := by
  rw [StaticD06.productMinimum_eq,StaticD06.productMinimum_eq,norm_mul,mul_pow]
  have Hd:=d06_norm_coeff_mass d
  have He:=d06_norm_coeff_mass e
  calc
    _ = (StaticD06.scale p/((d.factorial:ℝ)*e.factorial))*
        ((StaticD06.oscillatorWeight 1 d:ℝ)*‖d06NormCoeff d‖^2)*
        ((StaticD06.oscillatorWeight 1 e:ℝ)*‖d06NormCoeff e‖^2)*
        minimum (StaticD06.ordered p d e) StaticD06.twoLow := by ring
    _ = _ := by rw [Hd,He]; simp

theorem d06_endpoint_pair_min_zero {p : ℕ} (hp : 1≤p) :
    StaticD06.pairMinimum p (p-1) 1=0 := by
  obtain ⟨y,hy,hz⟩ := StaticD06.endpoint (p:=p) (j:=p-1) (by omega)
  have H : minimum (StaticD06.active p (p-1)) StaticD06.oneLow=0 := by
    apply le_antisymm
    · have h:=minimum_le (fun v _=>(StaticD06.active_form p (p-1)).nonneg v) hy
      simpa [StaticD06.active,show p-1<p by omega,hz] using h
    · exact le_minimum ⟨y,hy⟩ (fun v _=>(StaticD06.active_form p (p-1)).nonneg v)
  rw [StaticD06.pairMinimum_eq,H]
  simp

theorem four_delta_eq_d06 {p : ℕ} (hp : 3≤p) :
    fourDelta (p-3)=StaticD06.scale p*StaticD06.excess p (p-3) (p-1) := by
  let r : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let d:=p-3
  let e:=p-1
  have hd : d<p := by dsimp [d]; omega
  have he : e<p := by dsimp [e]; omega
  have hpar : d%2=(p-1)%2 := by dsimp [d]; omega
  have hpar' : e%2=(p-1)%2 := rfl
  have H := exact_physical_four_delta d r
  rw [show d+3=p by dsimp [d]; omega,
    show d+2=e by dsimp [d,e]; omega] at H
  have h : e=p-1:=rfl
  rw [h] at H
  rw [d06_tensor_normalized_minimum (by omega : 1≤p) hd he hpar hpar',
    d06_pair_normalized_minimum (by omega : 1≤p) hd hpar,
    d06_tensor_normalization_cancel,d06_pair_normalization_cancel] at H
  have hv:=StaticD06.local_value hd he (1:ℂ)
  unfold StaticD06.localExcess at hv
  rw [show e=p-1 from rfl,d06_endpoint_pair_min_zero (by omega : 1≤p)] at hv
  simp at hv
  linarith

end
end FQHEResearch.StaticD05.ChartBinding
