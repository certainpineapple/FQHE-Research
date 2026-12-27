import FQHEResearch.JainA06Transfer
import FQHEResearch.JainA06SixWitness

/-! §14. A witness at k particles forces a k-body term. For a
highest-weight witness the relative angular momentum is also forced. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02PhysicalDelta JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA02AlgebraicZeroUpper
open JainA01HighestProjection

variable {p M n : ℕ} {I : Type} {L : I → Term M}

theorem forced_size (hm : p-1 ≤ M) (h : Matches p L) (hl : 1 ≤ n) (hu : n ≤ 5)
    {f : FluxSpace n M} (hb : Before p f.val) (ht : ¬ Target p (physicalEquiv n M f)) :
    ∃ i, (L i).k = n ∧ ¬ Satisfies (L i).dir (physicalEquiv n M f) := by
  have hn : ¬ Kernel L (physicalEquiv n M f) := mt (h n hl hu f hb.stats).mp ht
  unfold Kernel at hn
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,?_,hi⟩
  rcases lt_trichotomy (L i).k n with hh|hh|hh
  · exact False.elim (hi (lower_satisfies hm h hb hu i hh))
  · exact hh
  · exact False.elim (hi (satisfies_absent _ _ hh))

theorem peak_rejected {d : ℕ} (hl : 1 ≤ n) (hu : n ≤ 4)
    {f : FluxSpace n M} (hne : f.val ≠ 0)
    (hr : globalRaise f.val = 0) (hd : IsHomogeneous f.val d)
    (hc : d < cutoff p (n+1)) : ¬ Target p (physicalEquiv n M f) := by
  intro ht
  have hm := ht.1 n hl (by omega) hu Finset.univ (by simp)
  rw [high_relative_iff _ _ _ 0 (Finset.mem_univ _)] at hm
  exact (not_le_of_gt hc) ((highest_relative_iff _ _ (Finset.mem_univ _) _ d f
    (fun he => hne (congrArg Subtype.val he)) (Subtype.ext hr) ((weight_grade f).mpr hd)).mp hm)

theorem forced_peak (hm : p-1 ≤ M) (h : Matches p L) (hl : 1 ≤ n) (hu : n ≤ 4)
    {f : FluxSpace n M} {d : ℕ} (hb : Before p f.val) (hne : f.val ≠ 0)
    (hr : globalRaise f.val = 0) (hd : IsHomogeneous f.val d)
    (hc : d < cutoff p (n+1)) :
    ∃ i, (L i).k = n ∧ (L i).dir.m = d := by
  obtain ⟨i,hi,hx⟩ := forced_size hm h hl (by omega) hb (peak_rejected hl hu hne hr hd hc)
  refine ⟨i,hi,?_⟩
  subst n
  by_contra hne
  apply hx
  rw [satisfies_self _ hb.stats]
  apply Pass.distinct _ _ hne
  rw [peak_flux_iff]
  exact ⟨Subtype.ext hr,(weight_grade f).mpr hd⟩

theorem forced_pair (hm : 5*p+1 ≤ M) (h : Matches p L) (i : PairIndex p) :
    ∃ j, (L j).k = 1 ∧ (L j).dir.m = pairDeficit p i := by
  have hlt : pairDeficit p i < p-1 := pair_lt i
  let f : FluxSpace 1 M := ⟨Delta 1 ^ pairDeficit p i,pair_flux (by omega)⟩
  have hb : Before p f.val := by
    refine ⟨Delta_stats ?_,?_⟩
    · unfold pairDeficit; omega
    · intro S hl hu; omega
  exact forced_peak (by omega) h (by decide) (by decide) (f:=f) hb
    (pow_ne_zero _ (Delta_ne _)) (Delta_raising _ _) (pair_power_grade _) (pair_lt i)

theorem forced_column (hp : 1 ≤ p) (hm : 5*p+1 ≤ M) (h : Matches p L)
    (hl : 2 ≤ n) (hu : n ≤ 4) : ∃ i, (L i).k = n ∧ (L i).dir.m = deficit p n := by
  have hf : bottomFlux p n ≤ M := by unfold bottomFlux; split_ifs <;> omega
  let f : FluxSpace n M := ⟨column p n,column_bound hp hl hu hf⟩
  obtain ⟨hn,hb,hr,hd,hc⟩ := column_spec hp hl hu
  exact forced_peak (by omega) h (by omega) hu (f:=f) hb hn hr hd hc

theorem forced_six (hp : 1 ≤ p) (hm : 5*p+1 ≤ M) (h : Matches p L) :
    ∃ i, (L i).k = 5 := by
  obtain ⟨f,hb,he⟩ := six_witness hp hm
  have ht : ¬ Target p (physicalEquiv 5 M f) := by
    intro hz
    exact he ((satisfies_self _ hb.stats).mp hz.2 0)
  obtain ⟨i,hi,_⟩ := forced_size (by omega) h (by decide) (by decide) hb ht
  exact ⟨i,hi⟩

end FQHEResearch.JainA06
