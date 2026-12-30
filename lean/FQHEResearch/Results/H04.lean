import FQHEResearch.PairedH04Selection
import FQHEResearch.PairedH04Taylor
import FQHEResearch.PairedH04Evaluation
import FQHEResearch.PairedH04Edges

/-! H04 · Four- and seven-electron contacts select the two physical branches. -/

namespace FQHEResearch.Results.H04

export FQHEResearch.PairedH04 (kernelA kernelB select_paired select_empty
  select_regular coexistence_selection A_paired A_regular B_regular B_paired
  B_automatic four_degree seven_degree four_quotient seven_test_eq
  seven_factor three_b_plus_c translate_singlet pass_iff contact_iff)

export FQHEResearch.PairedH04 (contact_positive contact_expectation seven_dvd)

end FQHEResearch.Results.H04
