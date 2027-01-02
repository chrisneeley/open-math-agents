import OMAReductions.R_oeis_a120299_R1_H2_R1

-- Credit: @chrisneeley

open OMA.S_oeis_a120299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a120299_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  decide +kernel
