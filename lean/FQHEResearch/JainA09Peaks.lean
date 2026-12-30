import FQHEResearch.JainA09Kernels
import FQHEResearch.JainA09Descendants

/-! Paper I, §§26–28. With six particles the kernels have equal
threshold peaks. Above the threshold, one keeps either all peaks
or just the internal clustering conditions. -/

namespace FQHEResearch.JainA09Peaks
open FQHEResearch
open JainA02FluxBasis JainA02PhysicalHilbert JainA02PhysicalRelative
open JainA01OriginalHamiltonian JainA01HighestProjection JainA01LocalRieszDirection
open JainA09Comparison JainA09Kernels JainA09Internal JainA09Invariant
open JainA09Rule JainA09Direction JainA09Exchange JainA09Descendants
open JainA09Profile JainA09Pole

variable {a p M t m : ℕ} {S : Finset (Fin (a+1))}

theorem peak_high (ht : t ≤ m) : peakSpace (M:=M) S m ≤ highRelativeSpan S t := by
  intro x hx
  obtain ⟨f,rfl⟩ := (physicalEquiv a M).surjective x
  obtain ⟨hr,hz⟩ := (peak_flux _ _ _).mp hx
  exact Submodule.subset_span ⟨f,m,0,ht,hr,hz,rfl⟩

theorem below_empty {U : Submodule ℂ (H a M)} (ho : S.Nonempty)
    (hU : U ≤ highRelativeSpan S t) (hm : m < t) : highest S U m = ⊥ := by
  obtain ⟨o,ho⟩ := ho
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨f,rfl⟩ := (physicalEquiv a M).surjective x
  obtain ⟨hr,hz⟩ := (peak_flux _ _ _).mp hx.2
  have h := hU hx.1
  rw [← relative_equals_highest_sectors _ _ ho,relativeH_mem] at h
  have he : f = 0 := by
    by_contra hn
    exact (not_le_of_gt hm) ((highest_relative_iff S o ho t m f hn hr hz).mp h)
  rw [he,(physicalEquiv a M).map_zero]
  exact Submodule.zero_mem _

theorem rot_above (hp : 1 ≤ p) (ht : 2*sixCut p ≤ 6*M) (hm : sixCut p < m) :
    highest Finset.univ (rotKernel p M) m = highest Finset.univ (sector 5 p M) m := by
  rw [rot_eq hp,six_rule (by decide) ht]
  refine le_antisymm (fun _ h => ⟨h.1.1,h.2⟩) ?_
  intro x hx
  exact ⟨⟨hx.1,peak_high hm.le hx.2,Submodule.mem_sup_left (peak_high hm hx.2)⟩,hx.2⟩

theorem accepted_peak {A : Submodule ℂ (H a M)} {x : H a M}
    (hx : x ∈ accepted S t A) (hy : x ∈ peakSpace S t) : x ∈ A := by
  have he : x ∈ A.comap (pole S t) := core_le _ _ hx
  obtain ⟨f,rfl⟩ := (physicalEquiv a M).surjective x
  have hz := ((peak_flux _ _ _).mp hy).2
  rwa [Submodule.mem_comap,pole_weight _ hz,if_pos rfl] at he

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem full_above (hm : sixCut p < m) :
    highest Finset.univ (fullKernel p M g g6) m =
      highest Finset.univ (sector 5 p M ⊓ internal Finset.univ p) m := by
  rw [full_eq g g6 hg hg6]
  refine le_antisymm (fun _ h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩) ?_
  intro x hx
  exact ⟨⟨hx.1.1,hx.1.2,above_Q _ Finset.univ_nonempty p (peak_high hm hx.2)⟩,hx.2⟩

theorem threshold (hp : 1 ≤ p) (ht : 2*sixCut p ≤ 6*M) :
    highest Finset.univ (rotKernel p M) (sixCut p) =
      highest Finset.univ (fullKernel p M g g6) (sixCut p) := by
  unfold highest
  refine le_antisymm ?_ (inf_le_inf (full_le_rot g g6 hg hg6 hp ht) le_rfl)
  rw [rot_eq hp,full_eq g g6 hg hg6]
  intro x hx
  simp only [Submodule.mem_inf] at hx ⊢
  have he := accepted_peak hx.1.2 hx.2
  rw [sixPeak,Submodule.mem_inf] at he
  exact ⟨⟨hx.1.1,he.2⟩,hx.2⟩

end FQHEResearch.JainA09Peaks
