import FQHEResearch.JainA06Proper

/-! §14. Every two-particle peak is a Vandermonde power. Its parity
selects precisely the listed pair exclusions. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02PhysicalDelta JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA02AlgebraicZeroUpper

variable {p d M : ℕ}

abbrev PairIndex (p : ℕ) := Fin ((p-1)/2)
def pairDeficit (p : ℕ) (i : PairIndex p) := (p-1)%2 + 2*i.val

theorem pair_injective (p : ℕ) : Function.Injective (pairDeficit p) := by
  intro i j he
  apply Fin.ext
  unfold pairDeficit at he
  omega

theorem pair_lt (i : PairIndex p) : pairDeficit p i < cutoff p 2 := by
  have := i.isLt
  simp [cutoff,pairDeficit]
  omega

theorem pair_power_grade (d : ℕ) : IsHomogeneous (Delta 1 ^ d) d := by
  simpa [Nat.choose] using Delta_grade 1 d

theorem pair_flux (hm : d ≤ M) : Delta 1 ^ d ∈ FluxSpace 1 M := by
  intro i
  apply (degreeOf_pow_le _ _ _).trans
  simpa [Delta_coordinate_degree] using hm

theorem Delta_stats (h : d%2 = (p-1)%2) : Statistics p (Delta 1 ^ d) := by
  intro σ
  let s : P 1 := ((Equiv.Perm.sign σ:ℤ):P 1)
  have hs : s^2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t <;> simp [s,t]
  have he (m : ℕ) : s^m = s^(m%2) := by
    conv_lhs => rw [← Nat.mod_add_div m 2]
    rw [pow_add,pow_mul,hs,one_pow,mul_one]
  rw [map_pow,Delta_rename,mul_pow]
  exact congrArg (fun a => a * Delta 1^d) ((he d).trans (h ▸ (he (p-1)).symm))

theorem pair_line {f : FluxSpace 1 M} (hb : Before p f.val) (hne : f ≠ 0)
    (hr : raiseFlux Finset.univ f = 0)
    (hz : zFlux Finset.univ f = weightAt (N:=1) M Finset.univ d • f)
    (hcut : d < cutoff p 2) :
    ∃ i : PairIndex p, d = pairDeficit p i ∧ ∃ a : ℂ, f.val = C a * Delta 1 ^ d := by
  have hdvd : Delta 1 ^ d ∣ f.val := by
    apply Delta_dvd_from_relative_pairs
    intro a b hab
    have he : ({a,b} : Finset _) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hab])
    rw [he]
    exact (highest_relative_iff _ a (Finset.mem_univ _) d d f hne hr hz).mpr le_rfl
  obtain ⟨g,hg⟩ := hdvd
  have hf := (weight_grade f).mp hz
  have hn : f.val ≠ 0 := fun h => hne (Subtype.ext h)
  rw [hg] at hf hn
  obtain ⟨m,he,hm⟩ := homogeneous_division hf hn (pair_power_grade d)
  obtain ⟨a,rfl⟩ := homogeneous_constant (show IsHomogeneous g 0 by
    rwa [show m = 0 by omega] at hm)
  have hs := hb.stats (Equiv.swap 0 1)
  rw [hg,map_mul,map_pow,Delta_rename,rename_C,mul_pow,mul_assoc] at hs
  have heq := mul_right_cancel₀ hn hs
  rw [Equiv.Perm.sign_swap (by decide)] at heq
  have hpar : d%2 = (p-1)%2 := by
    have hpow (m : ℕ) : (-1:P 1)^m = (-1:P 1)^(m%2) := by
      conv_lhs => rw [← Nat.mod_add_div m 2]
      rw [pow_add,pow_mul,neg_sq,one_pow,one_pow,mul_one]
    have ht := congrArg (eval fun _ => (0:ℂ)) heq
    norm_num only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one] at ht
    rw [hpow,hpow (p-1)] at ht
    apply Classical.byContradiction
    intro h
    rcases (show d%2 = 0 ∧ (p-1)%2 = 1 ∨ d%2 = 1 ∧ (p-1)%2 = 0 by omega) with
      ⟨hd,hp⟩|⟨hd,hp⟩ <;> norm_num [hd,hp] at ht
  change d < p-1 at hcut
  exact ⟨⟨d/2,by omega⟩,by simp [pairDeficit]; omega,a,hg.trans (mul_comm _ _)⟩

end FQHEResearch.JainA06
