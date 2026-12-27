import FQHEResearch.ChargedB01ActualShells

open MeasureTheory
open scoped BigOperators Interval
namespace FQHEResearch
open JainSphereAngular JainSphereChart JainSpherePhysicalRows JainFullShellRows

theorem chargedB01Angular_continuous (k : ℤ) :
    Continuous (angularMode k) := by
  unfold angularMode
  fun_prop

/-- Orthogonal angular extraction for an arbitrary finite expansion,
including several labels of equal weight. -/
theorem chargedB01Fourier_extract {I : Type*} [Fintype I]
    (c : I→ℂ) (w : I→ℤ) (k : ℤ) :
    (∫ φ : ℝ in (0:ℝ)..(2*Real.pi),
      angularMode (-k) φ*(∑ i,c i*angularMode (w i) φ)) =
      (∑ i,if w i=k then c i else 0)*((2*Real.pi:ℝ):ℂ) := by
  classical
  have he (φ : ℝ) : angularMode (-k) φ*(∑ i,c i*angularMode (w i) φ) =
      ∑ i,c i*angularMode (-k+w i) φ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [angularMode_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [angular_radial_constant]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hh : -k+w i=0 ↔ w i=k := by omega
    simp [hh]
  · intro i hi
    exact (continuous_const.mul (chargedB01Angular_continuous _)).intervalIntegrable _ _

/-- Extract actual weight-k radial coefficient from the chart.
A and B are kept separate to retain the original spinor convention. -/
theorem chargedB01ShellChart_Fourier (m : ℕ) (F : Full m) (x : ℝ) (k : ℤ) :
    (∫ φ : ℝ in (0:ℝ)..(2*Real.pi),
      angularMode (-k) φ * chargedB01ShellChart m F x φ) =
      ((∑ i : Fin (m+2), if (i.val:ℤ)=k then
          F.1 i*(radialAmp (1+(m+1-i.val)) i.val x:ℂ) else 0)+
        ∑ i : Fin (m+2), if (i.val:ℤ)-1=k then
          F.2 i*(radialAmp (m+1-i.val) (1+i.val) x:ℂ) else 0)*
        ((2*Real.pi:ℝ):ℂ) := by
  classical
  let a : Fin (m+2)→ℂ := fun i=>F.1 i*(radialAmp (1+(m+1-i.val)) i.val x:ℂ)
  let b : Fin (m+2)→ℂ := fun i=>F.2 i*(radialAmp (m+1-i.val) (1+i.val) x:ℂ)
  have he (φ : ℝ) : chargedB01ShellChart m F x φ =
      (∑ i : Fin (m+2), a i*angularMode (i.val:ℤ) φ)+
        ∑ i : Fin (m+2), b i*angularMode ((i.val:ℤ)-1) φ := by
    unfold chargedB01ShellChart
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [rowInput,if_pos rfl,if_true,Bool.false_eq_true,if_false,anti_u,anti_v,chartMode,a,b]
    ring
  simp_rw [he,mul_add]
  rw [intervalIntegral.integral_add,
    chargedB01Fourier_extract a (fun i=>(i.val:ℤ)) k,
    chargedB01Fourier_extract b (fun i=>(i.val:ℤ)-1) k]
  · unfold a b
    ring
  · apply Continuous.intervalIntegrable
    apply (chargedB01Angular_continuous _).mul
    exact continuous_finset_sum _ (fun i hi=>continuous_const.mul (chargedB01Angular_continuous _))
  · apply Continuous.intervalIntegrable
    apply (chargedB01Angular_continuous _).mul
    exact continuous_finset_sum _ (fun i hi=>continuous_const.mul (chargedB01Angular_continuous _))

theorem chargedB01ShellChart_zero_weight (m : ℕ) (F : Full m) (x : ℝ) (k : ℤ)
    (h : ∀ φ, chargedB01ShellChart m F x φ=0) :
    (∑ i : Fin (m+2), if (i.val:ℤ)=k then
          F.1 i*(radialAmp (1+(m+1-i.val)) i.val x:ℂ) else 0)+
        (∑ i : Fin (m+2), if (i.val:ℤ)-1=k then
          F.2 i*(radialAmp (m+1-i.val) (1+i.val) x:ℂ) else 0) = 0 := by
  have he := chargedB01ShellChart_Fourier m F x k
  simp only [h,mul_zero,intervalIntegral.integral_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right
    (by exact_mod_cast (show 2*Real.pi≠0 by positivity))

end FQHEResearch
