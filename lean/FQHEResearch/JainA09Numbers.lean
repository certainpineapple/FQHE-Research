import FQHEResearch.JainA09SlaterRank

/-! Paper I, §28. Exact Slater counts from the binary recurrence;
the magnetic dimension of a copy is not included here. -/

namespace FQHEResearch.JainA09Numbers
open FQHEResearch Module
open JainA09SlaterRank JainA09Subsets JainA09Exchange
open JainA09Descendants JainA09Multiplicity

noncomputable abbrev freePeak (M t : ℕ) := highest Finset.univ (sector 5 2 M) t

theorem fermion_count (M t : ℕ) (ht : 2*(t+1) ≤ 6*M) :
    count (M+1) 6 (t+1) = count (M+1) 6 t + finrank ℂ (freePeak M (t+1)) := by
  have h := adjacent (sector_global 5 2 M) (t:=t) (by simpa using ht)
  change finrank ℂ (Fermions 5 M (t+1)) =
    finrank ℂ (Fermions 5 M t) + finrank ℂ (freePeak M (t+1)) at h
  rw [weight_count,weight_count] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem weights_twelve :
    count 13 6 33 = 88 ∧ count 13 6 34 = 90 ∧
    count 13 6 35 = 94 ∧ count 13 6 36 = 94 := by decide +kernel

theorem high_counts :
    finrank ℂ (freePeak 12 34) = 2 ∧ finrank ℂ (freePeak 12 35) = 4 ∧
    finrank ℂ (freePeak 12 36) = 0 := by
  obtain ⟨a,b,c,d⟩ := weights_twelve
  have h := fermion_count 12 33 (by decide)
  have i := fermion_count 12 34 (by decide)
  have j := fermion_count 12 35 (by decide)
  change count 13 6 34 = count 13 6 33 + finrank ℂ (freePeak 12 34) at h
  change count 13 6 35 = count 13 6 34 + finrank ℂ (freePeak 12 35) at i
  change count 13 6 36 = count 13 6 35 + finrank ℂ (freePeak 12 36) at j
  omega

set_option maxHeartbeats 2000000 in
theorem example_counts : count 27 6 32 = 163 ∧ count 27 6 33 = 199 := by decide +kernel

theorem example_peaks :
    (∑ m ∈ Finset.range 33, finrank ℂ (freePeak 26 m)) = 163 ∧
    finrank ℂ (freePeak 26 33) = 36 := by
  obtain ⟨a,b⟩ := example_counts
  have h := fermion_count 26 32 (by decide)
  change count 27 6 33 = count 27 6 32 + finrank ℂ (freePeak 26 33) at h
  refine ⟨?_,by omega⟩
  have he := weight_dimension (sector_global 5 2 26) (t:=32) (by decide)
  exact he.symm.trans ((weight_count _ _ _).trans a)

end FQHEResearch.JainA09Numbers
