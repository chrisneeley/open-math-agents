import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step DiophantineTuple.hasUniqueExtension_of_forall.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction DiophantineTuple.hasUniqueExtension_of_forall.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro a b c h n he ho
  exact (ho he).elim
