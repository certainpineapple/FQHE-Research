import FQHEResearch.PairedH01Paired

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainActualPartial

variable {m : ℕ}

/-- Evaluate at distinct real coordinates. -/
theorem squareDelta_pos (I : Finset (Fin (m+1))) :
    ∃ r : ℝ, 0 < r ∧ eval (fun i : Fin (m+1) => (i.val:ℂ)) (squareDelta I) = (r:ℂ) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp [squareDelta]⟩
  | @insert a I ha ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨(∏ i ∈ I, ((i.val:ℝ)-a.val)^2)*r, mul_pos (Finset.prod_pos ?_) hr, ?_⟩
    · intro i hi
      have hn : i.val ≠ a.val := fun h => ha ((Fin.ext h : i = a) ▸ hi)
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn))
    · rw [squareDelta_insert I a ha, map_mul, he, map_prod]
      simp

theorem paired_ne (k p : ℕ) : paired k p ≠ 0 := by
  letI : NoZeroDivisors (P (N k)) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  unfold paired pairTerm
  rw [← Finset.mul_sum]
  apply mul_ne_zero (pow_ne_zero _ (Delta_ne _))
  choose r hr he using (squareDelta_pos (m:=N k))
  have hn : (groups k).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    rw [Finset.card_univ, Fintype.card_fin, count_eq]
    omega
  have hpos : 0 < ∑ I ∈ groups k, r I ^ 3 * r Iᶜ :=
    Finset.sum_pos (fun I _ => mul_pos (pow_pos (hr I) _) (hr _)) hn
  intro hz
  have h := congrArg (eval (fun i : Fin (N k+1) => (i.val:ℂ))) hz
  simp only [map_sum, map_mul, map_pow, he, map_zero] at h
  exact hpos.ne' (by exact_mod_cast h)

noncomputable def pairedState (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0) : W k p :=
  ⟨(particleComplexEquiv (k+2)).symm (paired k p), by
    rw [(original_W_eq_Z k p hp).1]
    change particleComplexEquiv (k+2) ((particleComplexEquiv (k+2)).symm (paired k p)) ∈ Z k p
    rw [AlgEquiv.apply_symm_apply]
    exact paired_in_Z k p hp hk⟩

theorem paired_transport (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0) :
    particleComplexEquiv (k+2) (pairedState k p hp hk).val = paired k p :=
  AlgEquiv.apply_symm_apply _ _

theorem pairedState_ne (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0) :
    pairedState k p hp hk ≠ 0 := by
  intro hz
  apply paired_ne k p
  rw [← paired_transport k p hp hk, hz, Submodule.coe_zero, map_zero]

end FQHEResearch.PairedH01
