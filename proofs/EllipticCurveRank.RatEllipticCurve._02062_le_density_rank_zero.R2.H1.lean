import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R2

-- Step EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R2.H1
-- Credit: @chrisneeley

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R2.H1 := by
  rw [OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R2.H1, Filter.eventually_atTop]
  refine ⟨4, fun H hH => ⟨?_, ?_⟩⟩
  · have hinj : Function.Injective (fun E : RatEllipticCurve => (E.A, E.B)) := by
      intro E₁ E₂ h
      cases E₁; cases E₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have hsub : (fun E : RatEllipticCurve => (E.A, E.B)) '' heightLE H ⊆
        Set.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Set.Icc (-(H : ℤ)) (H : ℤ) := by
      rintro _ ⟨E, hE, rfl⟩
      simp only [heightLE, Set.mem_setOf_eq, naiveHeight, max_le_iff] at hE
      have hA_nat : E.A.natAbs ≤ H := by
        have h1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := Nat.le_self_pow (by decide) _
        omega
      have hB_nat : E.B.natAbs ≤ H := by
        have h1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := Nat.le_self_pow (by decide) _
        omega
      have hA_int : -(H : ℤ) ≤ E.A ∧ E.A ≤ (H : ℤ) := by omega
      have hB_int : -(H : ℤ) ≤ E.B ∧ E.B ≤ (H : ℤ) := by omega
      exact ⟨hA_int, hB_int⟩
    have hfin : ((fun E : RatEllipticCurve => (E.A, E.B)) '' heightLE H).Finite :=
      ((Set.finite_Icc (-(H : ℤ)) (H : ℤ)).prod (Set.finite_Icc (-(H : ℤ)) (H : ℤ))).subset hsub
    exact hfin.of_finite_image hinj.injOn
  · refine ⟨⟨1, 0, ?_, by decide⟩, ?_⟩
    · intro p hp ⟨hdvd, _⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hle : (p ^ 4 : ℕ) ≤ 1 := by
        have hnat : p ^ 4 ∣ 1 := by exact_mod_cast hdvd
        exact Nat.le_of_dvd (by decide) hnat
      have hge : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp2 4
      omega
    · simp only [heightLE, Set.mem_setOf_eq, naiveHeight]
      norm_num
      omega
