import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos962.erdos_962.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos962.erdos_962.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d he ho
  exact (ho he).elim
