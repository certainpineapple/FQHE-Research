import FQHEResearch.StaticD05FiveTrialNormalizedLower
import FQHEResearch.StaticD05ActualContactUniform
import FQHEResearch.StaticD05LowestNull

/-! The original Rayleigh diameter uses real sSup and sInf rather
than extended reals. Establish genuine boundedness of the
connected values on normalized physical units before comparing
the positive trial to the exact null trial. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def unitRestrictedBound (p : ℕ) (I : Labels 5) : ℝ :=
  ∑ i ∈ I,∑ j ∈ I,pairContactConstant 5 p

theorem lowest_unit_contact_bound {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin 5} (hne : i≠j) {x : P 5} (hx : ‖x‖=1) :
    contact i j p (lowest x)≤pairContactConstant 5 p := by
  apply (actual_contact_window_bound hp hne (lowest x)).trans
  have H : (∑ b : Pattern 5,‖physicalPairWindow i j (p+2) (lowest x b)‖^2)≤1 := by
    calc
      _ ≤ ∑ b : Pattern 5,‖lowest x b‖^2 := Finset.sum_le_sum fun b _=>
        pow_le_pow_left₀ (norm_nonneg _) (physical_pair_window_contractive hne _ _) 2
      _ = 1 := by
        change waveFischerMass (lowest x)=1
        rw [lowest_wave_mass,hx,one_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left H (pair_contact_constant_nonneg 5 p)

theorem eliminated_unit_bounded {p M : ℕ} (hp : p=1 ∨ p=2)
    {x : P 5} (hx : x∈units 5 p M) (I : Labels 5) :
    0≤eliminated p M x I ∧ eliminated p M x I≤unitRestrictedBound p I := by
  have hrel : Relative 5 M x := hx.1
  have hnorm : ‖x‖=1 := by
    rw [units_eq] at hx
    exact hx.2.2
  refine ⟨le_minimum ⟨lowest _,lowest_mem hrel⟩ (fun F _=>restricted_nonneg p I F),?_⟩
  apply (minimum_le (fun F _=>restricted_nonneg p I F) (lowest_mem hrel)).trans
  unfold restricted unitRestrictedBound
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs with h
  · exact lowest_unit_contact_bound hp h.ne hnorm
  · exact pair_contact_constant_nonneg 5 p

theorem connected_unit_abs_bound {p M : ℕ} (hp : p=1 ∨ p=2)
    {x : P 5} (hx : x∈units 5 p M) :
    |connected p M x|≤∑ I∈subsets 5,unitRestrictedBound p I := by
  unfold connected
  calc
    _ ≤ ∑ I∈subsets 5,|(sign I:ℝ)*eliminated p M x I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro I hI
      have H := eliminated_unit_bounded hp hx I
      have hs : |(sign I:ℝ)|=1 := by simp [sign,abs_pow]
      rw [abs_mul,hs,one_mul,abs_of_nonneg H.1]
      exact H.2

theorem five_width_ge_difference {p M : ℕ} (hp : p=1 ∨ p=2)
    {x y : P 5} (hx : x∈units 5 p M) (hy : y∈units 5 p M) :
    connected p M x-connected p M y≤width 5 p M := by
  let C := ∑ I∈subsets 5,unitRestrictedBound p I
  have hb : BddAbove ((connected p M) '' units 5 p M) := by
    refine ⟨C,?_⟩
    rintro u ⟨z,hz,rfl⟩
    exact (abs_le.mp (connected_unit_abs_bound hp hz)).2
  have hl : BddBelow ((connected p M) '' units 5 p M) := by
    refine ⟨-C,?_⟩
    rintro u ⟨z,hz,rfl⟩
    exact (abs_le.mp (connected_unit_abs_bound hp hz)).1
  unfold width diameter
  exact sub_le_sub (le_csSup hb ⟨x,hx,rfl⟩) (csInf_le hl ⟨y,hy,rfl⟩)

end
end FQHEResearch.StaticD05.Sector
