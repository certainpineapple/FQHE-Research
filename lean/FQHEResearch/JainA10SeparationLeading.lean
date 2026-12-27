import FQHEResearch.JainA10SeparationOrbit
import FQHEResearch.JainA10SeparationRelative

/-! The symbol of the lowering operator on the diagonal filtration. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q F m d : ℕ} {u : FluxSpace q F}

theorem Channel.relative (hu : Channel m u) (o : Fin (q+1)) :
    u.val ∈ relativeIdeal o Finset.univ m := by
  by_cases hn : u = 0
  · rw [hn]; exact Ideal.zero_mem _
  exact (JainA02PhysicalRelative.highest_relative_iff Finset.univ o (Finset.mem_univ _)
    m m u hn hu.1 hu.2).mpr le_rfl

theorem lower_symbol (hu : Channel m u) (hd : d+2*m = (q+1)*F) (o : Fin (q+1)) :
    clusterLower F Finset.univ u.val - C (d:ℂ)*X o*u.val ∈
      relativeIdeal o Finset.univ (m+1) := by
  let I := relativeIdeal o Finset.univ (m+1)
  have h := quadratic_remainder (hu.relative o)
  have hR : vectorField Finset.univ 0 u.val = 0 := congrArg Subtype.val hu.1
  rw [hu.euler,hR,mul_zero,add_zero] at h
  have hs : (∑ i, diff o i * u.val) ∈ I :=
    Submodule.sum_mem _ (fun i _ => diff_mul_order (hu.relative o) i)
  simp only [diff, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hd' : (d:ℂ) = (q+1:ℂ)*F - 2*m := by
    apply eq_sub_of_add_eq
    exact_mod_cast hd
  convert Ideal.sub_mem I (Ideal.mul_mem_left I (C (F:ℂ)) hs) h using 1
  rw [clusterLower,hd']
  simp only [map_mul,map_sub,map_add,map_natCast,map_one,map_ofNat,Nat.cast_add,Nat.cast_one]
  ring

theorem lower_times_power (F j : ℕ) (o : Fin (q+1)) (f : P q) :
    clusterLower F Finset.univ (X o^j*f) =
      X o^j * clusterLower F Finset.univ f - C (j:ℂ)*X o^(j+1)*f := by
  unfold clusterLower
  rw [vector_mul, JainA02ClusterLie.vector_powX _ _ _ _ (Finset.mem_univ _)]
  simp only [map_natCast]
  cases j with
  | zero => simp
  | succ j => rw [Nat.add_sub_cancel]; ring

theorem lower_power_symbol (hu : Channel m u) (hd : d+2*m = (q+1)*F)
    (o : Fin (q+1)) {j : ℕ} (hj : j ≤ d) :
    clusterLower F Finset.univ (X o^j*u.val) - C ((d-j:ℕ):ℂ)*X o^(j+1)*u.val ∈
      relativeIdeal o Finset.univ (m+1) := by
  convert Ideal.mul_mem_left _ (X o^j) (lower_symbol hu hd o) using 1
  rw [lower_times_power, Nat.cast_sub hj, map_sub]
  ring

/-- Repeated lowering multiplies the symbol by d(d-1)⋯(d-j+1) Z^j. -/
theorem descent_symbol (hu : Channel m u) (hd : d+2*m = (q+1)*F)
    (o : Fin (q+1)) {j : ℕ} (hj : j ≤ d) :
    (descent (lowerFlux Finset.univ) j u).val - C (d.descFactorial j : ℂ) * X o^j*u.val ∈
      relativeIdeal o Finset.univ (m+1) := by
  induction j with
  | zero => simp [descent]
  | succ j ih =>
    let L := lowerLinear (N:=q) F Finset.univ
    let a := (d.descFactorial j : ℂ)
    let f := (descent (lowerFlux Finset.univ) j u).val
    have h : L (f-C a * (X o^j*u.val)) ∈ relativeIdeal o Finset.univ (m+1) := by
      rw [← mul_assoc (C a)]
      exact (relative_ladder_stable _ o (Finset.mem_univ _) F _ (ih (by omega))).2.1
    have he : C a * (X o^j*u.val) = a • (X o^j*u.val) := (Algebra.smul_def _ _).symm
    rw [map_sub, he, map_smul, Algebra.smul_def] at h
    change L f - C a * clusterLower F Finset.univ (X o^j*u.val) ∈ _ at h
    change L f - C (d.descFactorial (j+1) : ℂ) * X o^(j+1)*u.val ∈ _
    convert Ideal.add_mem _ h (Ideal.mul_mem_left _ (C a)
      (lower_power_symbol hu hd o (Nat.le_of_succ_le hj))) using 1
    rw [Nat.descFactorial_succ,Nat.cast_mul,map_mul]
    unfold a
    ring

end FQHEResearch.JainA10Separation
