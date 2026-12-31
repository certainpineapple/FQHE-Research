import FQHEResearch.StaticD05PairOrientationCovariance
import FQHEResearch.StaticD05ActualContactGram

/-! Convex averaging of the exact physical quadratic contact, not a
norm bound on unconstrained optimizing lifts. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 JainA08Orbit MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

theorem physical_character_norm (p : ℕ) (σ : Equiv.Perm (Fin s)) : ‖character p σ‖=1 := by
  have h := congrArg norm (character_square p σ)
  rw [norm_mul,norm_one] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [pow_two,h,one_pow]

theorem norm_average_sq_le {T E : Type*} [Fintype T] [Nonempty T]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : T→E) :
    ‖((Fintype.card T:ℂ)⁻¹) • ∑ t,f t‖^2 ≤
      ((Fintype.card T:ℝ)⁻¹)*∑ t,‖f t‖^2 := by
  have hn : (Fintype.card T:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht := norm_sum_le (Finset.univ : Finset T) f
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : T => (1:ℝ)) (fun t=>‖f t‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  have hb := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hs
  rw [norm_smul,norm_inv,Complex.norm_natCast,mul_pow]
  calc
    _ ≤ ((Fintype.card T:ℝ)⁻¹)^2*((Fintype.card T:ℝ)*∑ t,‖f t‖^2) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by field_simp [hn] <;> ring

theorem actual_contact_average_le {T : Type*} [Fintype T] [Nonempty T]
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin s} (hne : i≠j) (F : T→Wave s) :
    contact i j p (((Fintype.card T:ℂ)⁻¹) • ∑ t,F t) ≤
      ((Fintype.card T:ℝ)⁻¹)*∑ t,contact i j p (F t) := by
  simp only [contact_weighted_mass hp hne,Four.mass,weighted_pair_row_smul,weighted_pair_row_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  exact norm_average_sq_le (fun t=>weightedPairRow p i j (F t) a)

theorem actual_contact_signed_average_le {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) (F : Wave s) :
    contact i j p (signedWaveAverage p F) ≤
      ((Fintype.card (Equiv.Perm (Fin s)):ℝ)⁻¹)*
        ∑ σ : Equiv.Perm (Fin s),contact i j p (relabelWave σ F) := by
  unfold signedWaveAverage
  have h := actual_contact_average_le hp hne
    (fun σ : Equiv.Perm (Fin s)=>character p σ • relabelWave σ F)
  simpa only [actual_contact_smul hp hne,physical_character_norm,one_pow,one_mul] using h

end
end FQHEResearch.StaticD05
