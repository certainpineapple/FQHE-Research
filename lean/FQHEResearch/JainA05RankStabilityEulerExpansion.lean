import FQHEResearch.JainA05RankStabilityCompositions
import FQHEResearch.JainA05RankStabilityFiniteEuler
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.BigOperators

/-! Paper I, §11. The expansion at every finite order, with the
Euler denominators and the signs needed by the exterior argument. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior

variable {R I : Type*} [CommRing R] [Algebra ℂ R] [Fintype I]

noncomputable def amplitude (p : ℕ) (u : List ℕ+) : ℂ :=
  (-(p : ℂ))^u.length / denominator u

noncomputable def powerWord (B : I → R) (u : List ℕ+) : R :=
  (u.map (fun j => ∑ i, B i^j.val)).prod

theorem amplitude_cons (p : ℕ) (j : ℕ+) (u : List ℕ+) :
    (degreeWord (j::u) : ℂ) * amplitude p (j::u) = -(p:ℂ) * amplitude p u := by
  have hn : (degreeWord (j::u) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.add_pos_left j.2 _).ne'
  rw [amplitude, amplitude, List.length_cons, pow_succ', denominator, Nat.cast_mul]
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact mul_div_mul_left _ _ hn

theorem unitCross_expansion (B : I → R) (p : ℕ) (hp : 1 ≤ p) (d : ℕ) :
    (unitCross B p).coeff d = ∑ u ∈ compositions d, amplitude p u • powerWord B u := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simp [unitCross_zero,compositions,amplitude,denominator,powerWord]
    | succ n =>
      have hn : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      apply (smul_right_injective R hn)
      dsimp only
      rw [Algebra.smul_def, map_add, map_natCast, map_one, unitCross_rec B p hp n,
        compositions_sum, Finset.smul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [ih (n-k) (by omega), Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hw : degreeWord (part k::u) = n+1 := by
        rw [degreeWord_cons, degreeWord_composition _ _ hu]
        change k+1 + (n-k) = n+1
        omega
      have ha := amplitude_cons p (part k) u
      rw [hw, Nat.cast_add, Nat.cast_one] at ha
      rw [smul_smul, ha]
      change -(p:R) * ((_ : R) * (amplitude p u • powerWord B u)) =
        (-(p:ℂ)*amplitude p u) • ((∑ i, B i^(k+1)) * powerWord B u)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_neg, map_natCast]
      ring

end FQHEResearch.JainA05RankStability.Exterior
