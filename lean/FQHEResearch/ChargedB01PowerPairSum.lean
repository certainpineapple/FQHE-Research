import FQHEResearch.ChargedB01PowerPairCommute
import FQHEResearch.ChargedPairTensorCoefficient

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

theorem chargedPowerPairTensor_coefficient {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedHeadAlt T)
    (scale : ℂ) (f g : I→ℂ) (u : Fin q→I) :
    (∑ j, ∑ i, (T (Fin.cons i (Fin.cons j u))*
      (scale*(f i*g j-f j*g i)))) =
      2*scale*chargedContract g (chargedContract f T) u := by
  classical
  have h := chargedPairTensor_ordered_antisym T hAlt (fun i j=>f i*g j) u
  calc
    _=scale*(∑ j, ∑ i,(T (Fin.cons i (Fin.cons j u))*(f i*g j-f j*g i))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _=scale*(2*(∑ j, ∑ i,(T (Fin.cons i (Fin.cons j u))*(f i*g j)))) := by rw [h]
    _=2*scale*chargedContract g (chargedContract f T) u := by
      have he : (∑ j, ∑ i,(T (Fin.cons i (Fin.cons j u))*(f i*g j))) =
          chargedContract g (chargedContract f T) u := by
        simp only [chargedContract, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [he]
      ring

noncomputable def chargedPowerPairScalar (p : ℕ) (κ : ℂ) : ℂ :=
  ((p-1).factorial:ℂ)*(2*(p:ℂ)*κ)

theorem chargedPowerPairScalar_ne (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0) :
    chargedPowerPairScalar p κ≠0 := by
  unfold chargedPowerPairScalar
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (p-1))
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show p≠0 by omega))) hκ)

noncomputable def chargedPowerOrderedPair {a q : ℕ} (p : ℕ) (κ w : ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ) (r t : Fin 2 × Fin a) : MvPolynomial (Fin q) ℂ :=
  chargedPowerPairReduction p q w
    (chargedRowAt 0 (chargedPowerBasisA κ (chargedPowerC p) r) (chargedPowerBasisB r)
      (chargedRowAt 1 (chargedPowerBasisA κ (chargedPowerC p) t) (chargedPowerBasisB t)
        ((chargedDifference 0 1)^p*H)))

theorem chargedPowerOrderedPair_difference {a q : ℕ} (p : ℕ) (hp : 1≤p) (κ w : ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ) (r t : Fin 2 × Fin a) :
    chargedPowerOrderedPair p κ w H r t-chargedPowerOrderedPair p κ w H t r =
      C (chargedPowerPairScalar p κ*(chargedEvalCovector 0 w r*chargedEvalCovector 1 w t-
        chargedEvalCovector 0 w t*chargedEvalCovector 1 w r))*chargedPairSpecialize q w H := by
  unfold chargedPowerOrderedPair
  rw [←map_sub]
  have hne : (0:Fin (q+2))≠1 := by
    intro e
    have he := congrArg Fin.val e
    change 0=1 at he
    omega
  have he := congrArg (chargedPairSpecialize q w)
    (chargedPowerPair_diagonal_extract 0 1 hne p hp
      (chargedPowerBasisA κ (chargedPowerC p) r) (chargedPowerBasisB r)
      (chargedPowerBasisA κ (chargedPowerC p) t) (chargedPowerBasisB t) H)
  simp only [chargedPairSpecialize_collapse,map_mul,map_add,map_sub,
    chargedPairSpecialize_C,chargedPairSpecialize_lift_zero] at he
  change chargedPairSpecialize q w (chargedPowerDiff 1 (p-1) _)=_
  rw [he]
  have hs := congrArg (C : ℂ→+*MvPolynomial (Fin q) ℂ)
    (chargedPowerBasis_pair_scalar p κ w r t)
  simp only [map_add,map_mul,map_sub,map_ofNat,map_natCast] at hs
  unfold chargedPowerPairScalar
  simp only [map_mul,map_sub,map_ofNat,map_natCast]
  rw [hs]
  ring

/-- Exact ordered pair sum after head antisymmetry; now arbitrary
p and arbitrary spectator H, with no approximation to cross factors. -/
theorem chargedPowerOrderedPair_sum {a q : ℕ} (p : ℕ) (hp : 1≤p) (κ w : ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ)
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedHeadAlt T)
    (u : Fin q→Fin 2 × Fin a) :
    (∑ j,∑ i,C (T (Fin.cons i (Fin.cons j u)))*chargedPowerOrderedPair p κ w H i j) =
      C (chargedPowerPairScalar p κ*chargedContract (chargedEvalCovector 1 w)
        (chargedContract (chargedEvalCovector 0 w) T) u)*chargedPairSpecialize q w H := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  have h := chargedPairSum_antisym_mv T hAlt (chargedPowerOrderedPair p κ w H) u
  have hscalar := congrArg (C : ℂ→+*MvPolynomial (Fin q) ℂ)
    (chargedPowerPairTensor_coefficient T hAlt (chargedPowerPairScalar p κ)
      (chargedEvalCovector 0 w) (chargedEvalCovector 1 w) u)
  simp only [map_sum,map_mul] at hscalar
  simp only [chargedPowerOrderedPair_difference p hp,←mul_assoc,←Finset.sum_mul] at h
  simp only [map_mul] at h
  rw [hscalar] at h
  apply (mul_left_cancel₀ (show (2 : MvPolynomial (Fin q) ℂ)≠0 by
    have h2 : (C (2:ℂ) : MvPolynomial (Fin q) ℂ)=2 := by simp only [map_ofNat]
    rw [←h2]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num)))
  rw [←h]
  simp only [map_mul,map_ofNat]
  ring

end FQHEResearch
