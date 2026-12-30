import FQHEResearch.JainA09Pole
import FQHEResearch.JainA09Internal
import FQHEResearch.JainA09Width
import FQHEResearch.JainA01LocalRieszDirection
import FQHEResearch.JainA08Occupation

/-! Paper I, §27. A six-particle homogeneous polynomial below
15p+3 satisfying all internal five-body bounds fits the closed
shell at n=3. Thus A02 excludes it even at arbitrary larger flux. -/

open MvPolynomial
namespace FQHEResearch.JainA09SixLocal
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02OriginalSixEmpty
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Internal
open FQHEResearch.JainA09Pole
open FQHEResearch.JainA09Width
open FQHEResearch.JainA09Cap

variable {M p m : ℕ}

theorem exchange_invariant (p M : ℕ) : Invariant Finset.univ (exchangeSpace p M) := by
  constructor <;> intro x hx <;> rw [exchange_mem] at hx ⊢ <;> intro σ
  · rw [permH_raise,hx,map_smul]
  · rw [permH_lower,hx,map_smul]
  · rw [permH_z,hx,map_smul]

theorem exchange_iff (p : ℕ) (f : FluxSpace 5 M) :
    physicalEquiv _ _ f ∈ exchangeSpace p M ↔ Statistics p f.val := by
  rw [exchange_mem]
  constructor
  · intro h σ
    have he := h σ
    rw [permH,transport_apply,← map_smul] at he
    rw [← permFlux_val,(physicalEquiv 5 M).injective he]
    change _ • f.val = _
    rw [Algebra.smul_def,algebraMap_eq,map_pow,map_intCast]
  · intro h σ
    rw [permH,transport_apply,permFlux_of_parity f h,map_smul]

theorem local_bound (f : FluxSpace 5 M)
    (hi : physicalEquiv _ _ f ∈ internal Finset.univ p)
    (hz : zFlux Finset.univ f = weightAt (N:=5) M Finset.univ m • f)
    (i : Fin 6) : degreeOf i f.val ≤ m-(10*p+1) := by
  let S := Finset.univ.erase i
  have hs : S.card = 5 := by simp [S]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have ha : S ∈ activeClusters 5 := by simp [activeClusters,hs]
  have h := (internal_mem _ _ _).mp hi S ha (Finset.subset_univ _) o ho
  rw [relativeH_mem,hs] at h
  apply degreeOf_le_iff.mpr
  intro d hd
  have hc := mem_support_iff.mp hd
  have hh := euler_eigen_degree _ _ _ (weight_euler hz) d hc
  have hl : 10*p+1 ≤ subsetDegree S d := (relative_band ho f h d hc).1
  rw [split_degree (Finset.mem_univ i)] at hh
  unfold S at hl
  omega

theorem local_minimum (hp : 0 < p) (f : FluxSpace 5 M) (hn : f ≠ 0)
    (hs : Statistics p f.val) (hi : physicalEquiv _ _ f ∈ internal Finset.univ p)
    (hr : raiseFlux Finset.univ f = 0)
    (hz : zFlux Finset.univ f = weightAt (N:=5) M Finset.univ m • f) :
    sixCut p ≤ m := by
  by_contra h
  unfold sixCut at h
  have hcap : f.val ∈ FluxSpace 5 (flux 0 p) := by
    intro i
    apply (local_bound f hi hz i).trans
    simp only [flux]
    norm_num
    omega
  let f' : FluxSpace (N 0) (flux 0 p) := ⟨f.val,hcap⟩
  have hg : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (1:ℝ) := fun _ _ _ => one_pos
  have h0 : H0 p (fun _ => 1) (physicalEquiv _ _ f') = 0 := by
    rw [H0_relative_iff _ _ hg]
    intro S hS o ho
    exact (relativeH_mem S o _ f).mp ((internal_mem _ _ _).mp hi S hS (Finset.subset_univ _) o ho)
  have h6 := original_six_channels_empty 0 p hp _ hg f' hs h0 Finset.univ (by decide)
  have hrel := (lowProjector_zero_iff _ 0 (Finset.mem_univ _) _ f').mp h6
  exact h ((highest_relative_iff Finset.univ 0 (Finset.mem_univ _) _ m f hn hr hz).mp hrel)

theorem internal_high (hp : 0 < p) :
    exchangeSpace p M ⊓ internal Finset.univ p ≤ highRelativeSpan Finset.univ (sixCut p) := by
  apply invariant_induction ((exchange_invariant p M).inf (internal_invariant _ _))
  intro f m hn hf hr hz r
  have hm := local_minimum hp f hn ((exchange_iff p f).mp hf.1) hf.2 hr hz
  exact Submodule.subset_span ⟨f,m,r,hm,hr,hz,rfl⟩

end FQHEResearch.JainA09SixLocal
