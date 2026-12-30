import FQHEResearch.JainA09Peaks

/-! Paper I, §28. On the common six-particle threshold, the full
kernel is exactly the cap-restricted row space. -/

namespace FQHEResearch.JainA09Threshold
open FQHEResearch Module
open JainA02FluxBasis JainA02PhysicalHilbert JainA02PhysicalRelative
open JainA01OriginalHamiltonian JainA01HighestProjection JainA01LocalRieszDirection
open JainA01DirectionalQ JainA01EllBinding JainA09Ell JainA09Rows JainA09Allowed
open JainA09Kernels JainA09Internal JainA09Peaks JainA09Exchange
open JainA09Descendants JainA09Profile JainA09Coefficients JainA09First
open JainA08Occupation JainA02RelativeIdeal

variable {p M m : ℕ}

theorem peak_Q (hp : 1 ≤ p) (f : FluxSpace 5 M) (hs : Statistics p f.val)
    (hf : physicalEquiv _ _ f ∈ peakSpace Finset.univ (sixCut p)) :
    QAt p Finset.univ (physicalEquiv _ _ f) = 0 ↔ ell p f.val = 0 := by
  have hc : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
  let e := frameFor Finset.univ hc
  have hh := peak_high le_rfl hf
  have hr := ((peak_flux _ _ _).mp hf).1
  rw [QAt,dif_pos hc,directionalQ_ell_iff _ _ _ hp f hr hs (by rw [frame_clusterSet]; exact hh)]
  constructor
  · intro h
    have he := all_ell_frames e wholeFrame f hs h (fun x => nomatch x)
    rwa [whole_read] at he
  · intro h
    apply all_ell_frames wholeFrame e f hs
    intro v
    rw [whole_read,h]

theorem profile_peak (f : FluxSpace 5 M) :
    physicalEquiv _ _ f ∈ highest Finset.univ (sector 5 p M ⊓ internal Finset.univ p) m ↔
      f.val ∈ profile 5 p m := by
  rw [highest,Submodule.mem_inf,Submodule.mem_inf,sector_stats,profile_mem]
  tauto

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem threshold_iff (hp : 1 ≤ p) (f : FluxSpace 5 M) :
    physicalEquiv _ _ f ∈ highest Finset.univ (fullKernel p M g g6) (sixCut p) ↔
      f.val ∈ L6 p := by
  rw [six_allowed hp,allowedSix,Submodule.mem_inf,profile_mem,LinearMap.mem_ker]
  rw [highest,full_eq g g6 hg hg6]
  simp only [Submodule.mem_inf,sector_stats,LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hs,hi,hq⟩,ht⟩
    exact ⟨⟨ht,hs,hi⟩,(peak_Q hp f hs ht).mp hq⟩
  · rintro ⟨⟨ht,hs,hi⟩,hq⟩
    exact ⟨⟨hs,hi,(peak_Q hp f hs ht).mpr hq⟩,ht⟩

end FQHEResearch.JainA09Threshold
