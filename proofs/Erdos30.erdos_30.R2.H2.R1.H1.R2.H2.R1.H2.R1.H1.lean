import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro η hneg hpos
  exact (lt_asymm hneg hpos).elim
