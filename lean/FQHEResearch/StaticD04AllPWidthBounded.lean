import FQHEResearch.StaticD05FiveTrialNormalizedLower
import FQHEResearch.StaticD04AllOrderUniformWindow
import FQHEResearch.StaticD05LowestNull

/-! The original Rayleigh diameter uses real sSup and sInf rather
than extended reals. Establish genuine boundedness of the
connected values on normalized physical units before comparing
the positive trial to the exact null trial. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

theorem all_pair_contact_constant_nonneg (s p : ℕ) : 0≤allPairContactConstant s p := by
  unfold allPairContactConstant
  exact mul_nonneg (div_nonneg (StaticD01.planeWeight_pos p).le (by norm_num))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)))

def allUnitRestrictedBound (p : ℕ) (I : Labels s) : ℝ :=
  ∑ i ∈ I,∑ j ∈ I,allPairContactConstant s p

theorem all_lowest_unit_contact_bound {p : ℕ}
    {i j : Fin s} (hne : i≠j) {x : P s} (hx : ‖x‖=1) :
    contact i j p (lowest x)≤allPairContactConstant s p := by
  apply (all_contact_window_bound hne p (lowest x)).trans
  have H : (∑ b : Pattern s,‖physicalPairWindow i j (p+2) (lowest x b)‖^2)≤1 := by
    calc
      _ ≤ ∑ b : Pattern s,‖lowest x b‖^2 := Finset.sum_le_sum fun b _=>
        pow_le_pow_left₀ (norm_nonneg _) (physical_pair_window_contractive hne _ _) 2
      _ = 1 := by
        change waveFischerMass (lowest x)=1
        rw [lowest_wave_mass,hx,one_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left H (all_pair_contact_constant_nonneg s p)

theorem all_eliminated_unit_bounded {p M : ℕ}
    {x : P s} (hx : x∈units s p M) (I : Labels s) :
    0≤eliminated p M x I ∧ eliminated p M x I≤allUnitRestrictedBound p I := by
  have hrel : Relative s M x := hx.1
  have hnorm : ‖x‖=1 := by
    rw [units_eq] at hx
    exact hx.2.2
  refine ⟨le_minimum ⟨lowest _,lowest_mem hrel⟩ (fun F _=>restricted_nonneg p I F),?_⟩
  apply (minimum_le (fun F _=>restricted_nonneg p I F) (lowest_mem hrel)).trans
  unfold restricted allUnitRestrictedBound
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs with h
  · exact all_lowest_unit_contact_bound h.ne hnorm
  · exact all_pair_contact_constant_nonneg s p

theorem all_connected_unit_abs_bound {p M : ℕ}
    {x : P s} (hx : x∈units s p M) :
    |connected p M x|≤∑ I∈subsets s,allUnitRestrictedBound p I := by
  unfold connected
  calc
    _ ≤ ∑ I∈subsets s,|(sign I:ℝ)*eliminated p M x I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro I hI
      have H := all_eliminated_unit_bounded hx I
      have hs : |(sign I:ℝ)|=1 := by simp [sign,abs_pow]
      rw [abs_mul,hs,one_mul,abs_of_nonneg H.1]
      exact H.2

theorem all_width_ge_difference {p M : ℕ}
    {x y : P s} (hx : x∈units s p M) (hy : y∈units s p M) :
    connected p M x-connected p M y≤width s p M := by
  let C := ∑ I∈subsets s,allUnitRestrictedBound p I
  have hb : BddAbove ((connected p M) '' units s p M) := by
    refine ⟨C,?_⟩
    rintro u ⟨z,hz,rfl⟩
    exact (abs_le.mp (all_connected_unit_abs_bound hz)).2
  have hl : BddBelow ((connected p M) '' units s p M) := by
    refine ⟨-C,?_⟩
    rintro u ⟨z,hz,rfl⟩
    exact (abs_le.mp (all_connected_unit_abs_bound hz)).1
  unfold width diameter
  exact sub_le_sub (le_csSup hb ⟨x,hx,rfl⟩) (csInf_le hl ⟨y,hy,rfl⟩)

end
end FQHEResearch.StaticD05.Sector
