import OMAReductions.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R2

-- Step CramerConjecture.cramer_conjecture.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction CramerConjecture.cramer_conjecture.R2.H2.R1.H2.R2
-- Credit: @chrisneeley

open Finset

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R2.H1 := by
  intro x w N hN
  let f : ℕ → ℝ := fun i =>
    if i ≤ x then 0
    else if i ≤ x + w then ((i - x : ℕ) : ℝ)
    else if i ≤ x + 2 * w then (w : ℝ)
    else if i < x + 3 * w then ((x + 3 * w - i : ℕ) : ℝ)
    else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    rcases hi with h1 | h2
    · simp [f, h1]
    · by_cases h1 : i ≤ x
      · simp [f, h1]
      · have h2' : ¬ i ≤ x + w := by omega
        have h3' : ¬ i ≤ x + 2 * w := by omega
        have h4' : ¬ i < x + 3 * w := by omega
        simp [f, h1, h2', h3', h4']
  · rcases eq_or_ne w 0 with rfl | hw
    · simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0)]
      exact Finset.sum_nonneg fun i _ => sq_nonneg (f i)
    · have hsub : Finset.Ioc (x + w) (x + 2 * w) ⊆ Finset.range N := by
        intro i hi
        simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
        omega
      have hle : ∑ i ∈ Finset.Ioc (x + w) (x + 2 * w), f i ^ 2 ≤ ∑ i ∈ Finset.range N, f i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg (f i)
      have hval : ∑ i ∈ Finset.Ioc (x + w) (x + 2 * w), f i ^ 2 = (w : ℝ) ^ 3 := by
        have hconst : ∀ i ∈ Finset.Ioc (x + w) (x + 2 * w), f i ^ 2 = (w : ℝ) ^ 2 := by
          intro i hi
          simp only [Finset.mem_Ioc] at hi
          have h1 : ¬ i ≤ x := by omega
          have h2 : ¬ i ≤ x + w := by omega
          have h3 : i ≤ x + 2 * w := by omega
          simp [f, h1, h2, h3]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ioc]
        have hcard : x + 2 * w - (x + w) = w := by omega
        rw [hcard, nsmul_eq_mul]
        ring
      linarith
  · have hbound : ∀ i ∈ Finset.range N, (f (i + 1) - f i) ^ 2 ≤
        if x ≤ i ∧ i < x + 3 * w then (1 : ℝ) else 0 := by
      intro i _
      dsimp only [f]
      by_cases h1 : i < x
      · have a1 : i ≤ x := by omega
        have a2 : i + 1 ≤ x := by omega
        have a3 : ¬ (x ≤ i ∧ i < x + 3 * w) := by omega
        simp [a1, a2, a3]
      · by_cases h2 : i < x + w
        · have a1 : x ≤ i ∧ i < x + 3 * w := by omega
          have b1 : i + 1 ≤ x + w := by omega
          have b2 : ¬ i + 1 ≤ x := by omega
          rw [if_pos a1, if_neg b2, if_pos b1]
          by_cases hix : i ≤ x
          · have hix' : i = x := by omega
            subst hix'
            simp
          · have hsub1 : (i + 1 - x : ℕ) = (i - x : ℕ) + 1 := by omega
            have hiw : i ≤ x + w := by omega
            rw [if_neg hix, if_pos hiw, hsub1, Nat.cast_add, Nat.cast_one]
            ring_nf
            norm_num
        · by_cases h3 : i < x + 2 * w
          · have a1 : x ≤ i ∧ i < x + 3 * w := by omega
            have b1 : ¬ i + 1 ≤ x := by omega
            have b2 : ¬ i + 1 ≤ x + w := by omega
            have b3 : i + 1 ≤ x + 2 * w := by omega
            have c1 : ¬ i ≤ x := by omega
            have c2 : i ≤ x + 2 * w := by omega
            rw [if_pos a1, if_neg b1, if_neg b2, if_pos b3, if_neg c1]
            by_cases hiw : i ≤ x + w
            · have hiw' : i = x + w := by omega
              rw [if_pos hiw, hiw']
              simp
            · rw [if_neg hiw, if_pos c2]
              norm_num
          · by_cases h4 : i < x + 3 * w
            · have a1 : x ≤ i ∧ i < x + 3 * w := by omega
              have c1 : ¬ i ≤ x := by omega
              have c2 : ¬ i ≤ x + w := by omega
              have b1 : ¬ i + 1 ≤ x := by omega
              have b2 : ¬ i + 1 ≤ x + w := by omega
              have b3 : ¬ i + 1 ≤ x + 2 * w := by omega
              rw [if_pos a1, if_neg b1, if_neg b2, if_neg b3, if_neg c1, if_neg c2]
              by_cases h2w : i ≤ x + 2 * w
              · rw [if_pos h2w]
                by_cases hlt : i + 1 < x + 3 * w
                · rw [if_pos hlt]
                  have hs : (x + 3 * w - (i + 1) : ℕ) + 1 = w := by omega
                  have hs' : ((x + 3 * w - (i + 1) : ℕ) : ℝ) + 1 = (w : ℝ) := by exact_mod_cast hs
                  nlinarith
                · rw [if_neg hlt]
                  have hw1 : w = 1 := by omega
                  subst hw1
                  norm_num
              · rw [if_neg h2w, if_pos h4]
                by_cases hlt : i + 1 < x + 3 * w
                · rw [if_pos hlt]
                  have hs : (x + 3 * w - (i + 1) : ℕ) + 1 = (x + 3 * w - i : ℕ) := by omega
                  have hs' : ((x + 3 * w - (i + 1) : ℕ) : ℝ) + 1 = ((x + 3 * w - i : ℕ) : ℝ) := by exact_mod_cast hs
                  nlinarith
                · rw [if_neg hlt]
                  have hs : (x + 3 * w - i : ℕ) = 1 := by omega
                  rw [hs]; norm_num
            · have a1 : ¬ (x ≤ i ∧ i < x + 3 * w) := by omega
              rw [if_neg a1]
              by_cases hix : i ≤ x
              · have hw0 : w = 0 := by omega
                subst hw0
                have hix' : i = x := by omega
                subst hix'
                simp
              · have c2 : ¬ i ≤ x + w := by omega
                have c3 : ¬ i ≤ x + 2 * w := by omega
                have b1 : ¬ i + 1 ≤ x := by omega
                have b2 : ¬ i + 1 ≤ x + w := by omega
                have b3 : ¬ i + 1 ≤ x + 2 * w := by omega
                have b4 : ¬ i + 1 < x + 3 * w := by omega
                simp [hix, c2, c3, h4, b1, b2, b3, b4]
    calc ∑ i ∈ Finset.range N, (f (i + 1) - f i) ^ 2
        ≤ ∑ i ∈ Finset.range N, (if x ≤ i ∧ i < x + 3 * w then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hbound
      _ = (((Finset.range N).filter (fun i => x ≤ i ∧ i < x + 3 * w)).card : ℝ) := by
          simp [Finset.sum_boole]
      _ ≤ ((Finset.Ico x (x + 3 * w)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
            exact hi.2)
      _ = 3 * (w : ℝ) := by
          rw [Nat.card_Ico]
          have : x + 3 * w - x = 3 * w := by omega
          rw [this, Nat.cast_mul, Nat.cast_ofNat]