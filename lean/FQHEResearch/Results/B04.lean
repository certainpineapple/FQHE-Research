import FQHEResearch.ChargedB04Empty
import FQHEResearch.ChargedB04Statistics
import FQHEResearch.ChargedB04Readout

/-! B04 · No zero mode at or below the single-quasiparticle flux.
The occupied third-shell label survives in a full L = (n+2)/2
multiplet. The effective flux variable is m = n−2. -/

namespace FQHEResearch.Results.B04

export FQHEResearch.ChargedB04OddBound (quotient_zero)
export FQHEResearch.ChargedB04Empty (original_H0_empty original_parent_empty)
export FQHEResearch.SingleQP (counts rows_exists recover project_mem project_statistics
  readout prefactor_ne cross_ne ladder project_casimir forbidden_jet
  trimer_projector_ne energy_positive)

end FQHEResearch.Results.B04
