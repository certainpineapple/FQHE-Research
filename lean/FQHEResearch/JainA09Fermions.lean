import FQHEResearch.JainA09LocalCount
import FQHEResearch.JainA06SixWitness
import FQHEResearch.JainA06Projector

/-! Paper I, §28. At flux eleven the isolated six-body projector
removes a single vector from the 924-dimensional fermion space. -/

namespace FQHEResearch.JainA09Fermions
open FQHEResearch Module
open JainA02PhysicalHilbert JainA02FluxBasis JainA02PhysicalRelative
open JainA02FluxOperators JainA02FluxEigen JainA02LadderAlgebra
open JainA01LocalRieszDirection JainA01OriginalHamiltonian
open JainA09Exchange JainA09Multiplets JainA09Multiplicity JainA09SlaterRank
open JainA09Numbers JainA09Subsets JainA09Ladder JainA09Profile

theorem total_fermions : finrank ℂ (sector 5 2 11) = 924 := by
  let W := fun m : ℕ => count 12 6 m - (if m = 0 then 0 else count 12 6 (m-1))
  have h (m : ℕ) (hm : m ∈ Finset.range 34) : finrank ℂ (freePeak 11 m) = W m := by
    cases m with
    | zero =>
      have he := weight_dimension (t:=0) (sector_global 5 2 11) (by decide)
      rw [Finset.sum_range_one] at he
      exact he.symm.trans (by simpa [W] using weight_count 5 11 0)
    | succ m =>
      have ht : m+1 < 34 := Finset.mem_range.mp hm
      have he := fermion_count 11 m (by omega)
      unfold W
      rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,he,Nat.add_sub_cancel_left]
  rw [multiplet_dimension (sector_global 5 2 11),
    show (Finset.univ : Finset (Fin (5+1))).card = 6 by decide]
  change ∑ m ∈ Finset.range 34, (66-2*m+1)*finrank ℂ (freePeak 11 m) = _
  refine Eq.trans (Finset.sum_congr rfl fun m hm => congrArg ((66-2*m+1)*·) (h m hm)) ?_
  unfold W
  decide +kernel

open JainA09Rank JainA09Kernels JainA09Threshold JainA09Allowed
open JainA02RelativeIdeal JainA02OriginalEq13 JainA09Boundary

set_option maxRecDepth 5000 in
theorem closed_rank {p M : ℕ} (hp : 1 ≤ p) (hm : M = 5*p+1)
    (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    finrank ℂ (fullKernel p M g g6) = 1 ∧ finrank ℂ (rotKernel p M) = 1 := by
  have he : rotKernel p M = fullKernel p M g g6 := by
    ext x
    obtain ⟨f,rfl⟩ := (physicalEquiv 5 M).surjective x
    simp only [rotKernel,fullKernel,Submodule.mem_inf,LinearMap.mem_ker,sector_stats]
    apply and_congr_right
    intro hs
    rw [JainA09Sphere.B6_zero hp f hs]
    exact three_closed g g6 hg hg6 hp hm f hs
  let u : P 5 := physicalNative 0 p
  have h1 : u ≠ 0 := native_ne hp
  have h2 : Submodule.span ℂ {u} ≤ FluxSpace 5 M := by
    rw [hm,Submodule.span_singleton_le_iff_mem]
    exact native_cap hp
  have h3 (f : FluxSpace 5 M) :
      physicalEquiv _ _ f ∈ fullKernel p M g g6 ↔ f.val ∈ Submodule.span ℂ {u} := by
    rw [Submodule.mem_span_singleton]
    constructor
    · have ht : M = flux 0 p := by unfold flux; norm_num; omega
      clear hm
      subst M
      intro hx
      have hs := (sector_stats f).mp hx.1
      obtain ⟨a,ha⟩ := (original_Eq31 0 p hp g g6 hg hg6 f hs).mp hx.2
      exact ⟨a,ha.symm⟩
    · rintro ⟨a,ha⟩
      have hl := (six_cap hp (f:=f.val) (hm ▸ f.prop)).mpr ⟨a,ha.symm⟩
      exact ((threshold_iff g g6 hg hg6 hp f).mpr hl).1
  rw [he,rank_transfer _ _ h3,inf_eq_left.mpr h2,finrank_span_singleton h1]
  exact ⟨rfl,rfl⟩

end FQHEResearch.JainA09Fermions
