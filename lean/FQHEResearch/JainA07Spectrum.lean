import FQHEResearch.JainA07Restricted

/-! Positive spectra of the full and reduced four-fermion operators.
All terms of each Hamiltonian carry unit coupling. -/

namespace FQHEResearch.JainA07

noncomputable def fullSpectrum : Multiset ℝ :=
  restrictedSpectrum fermions (compress allH) all_symmetric

noncomputable def reducedSpectrum : Multiset ℝ :=
  restrictedSpectrum fermions (compress redH) red_symmetric

set_option maxRecDepth 4000 in
theorem positive_trace_gap : reducedSpectrum.sum < fullSpectrum.sum :=
  restricted_gap fermions (compress redH) red_symmetric (compress allH) all_symmetric
    red_nonneg all_nonneg (fun B => trace_gap B)

theorem positive_spectra_ne : reducedSpectrum ≠ fullSpectrum :=
  fun h => positive_trace_gap.ne (congrArg Multiset.sum h)

end FQHEResearch.JainA07
