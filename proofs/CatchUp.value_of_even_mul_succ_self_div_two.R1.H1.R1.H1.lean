import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1

theorem OMA.solution : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1.H1 := by
  intro N hEven _ hN
  subst N
  change Even (1 : ℕ) at hEven
  rw [Nat.even_iff] at hEven
  omega
