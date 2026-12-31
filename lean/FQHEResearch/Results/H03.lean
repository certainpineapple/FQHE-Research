import FQHEResearch.PairedH03IndividualLocal

/-! H03 · Low disk sectors for finite nonzero complex t without an orbital cutoff.
The extra even-particle branch occurs at t = 2/3. -/

namespace FQHEResearch.Results.H03

export FQHEResearch.PairedH03 (disk_exact electron_exact even_electron_exact
  original_local_disk_count canonicalPairs_spec canonical_contact_iff diagonal_idem
  diagonal_remainder channels_order jet_diagonal_remainder contact_taylor_iff)

export FQHEResearch.PairedH03.DiskProjectors (passPenalty_zero passPenalty_expectation
  projectorSum_expectation projectorSum_zero physicalPass_mem pass_all_iff diskHamiltonian_zero
  diskHamiltonian_finrank diskHamiltonian_count localQPart_all_iff localPhysicalPass_mem
  local_pass_all_iff localDiskHamiltonian_expectation localDiskHamiltonian_zero
  local_grouped_kernel_eq localDiskHamiltonian_count localDiskHamiltonian_even_count)

end FQHEResearch.Results.H03
