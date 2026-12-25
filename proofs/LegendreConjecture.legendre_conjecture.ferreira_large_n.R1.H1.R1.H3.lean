import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
import Mathlib

-- Step LegendreConjecture.legendre_conjecture.ferreira_large_n.R1.H1.R1.H3
-- Credit: @chrisneeley

open Filter Real
open scoped Topology

namespace OMA.Proof_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H3

theorem main : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H3 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlim1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hlim2 : Tendsto (fun x : ℝ => (Real.log x / x ^ ((1 : ℝ) / 4)) ^ 2) atTop (𝓝 0) := by
    simpa using hlim1.pow 2
  have hlim_nat : Tendsto (fun p : ℕ => (Real.log (p : ℝ) / (p : ℝ) ^ ((1 : ℝ) / 4)) ^ 2)
      atTop (𝓝 0) := hlim2.comp tendsto_natCast_atTop_atTop
  have hc : (0 : ℝ) < Real.log 2 / 8 := by positivity
  filter_upwards [hlim_nat.eventually (gt_mem_nhds hc), eventually_ge_atTop 3] with p hp h3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hm_pos : 0 < p + 2 * p.sqrt := by omega
  have hm_le : p + 2 * p.sqrt ≤ 3 * p := by
    have := Nat.sqrt_le_self p
    omega
  have hlog_p_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hlog_m_le : Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have h1 : Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) ≤ Real.log (3 * (p : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le)
    have h2 : Real.log (3 * (p : ℝ)) = Real.log 3 + Real.log (p : ℝ) :=
      Real.log_mul (by norm_num) hp_pos.ne'
    have h3' : Real.log 3 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h3)
    linarith
  have hnatlog_le : (Nat.log 2 (p + 2 * p.sqrt) : ℝ) ≤
      Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (Nat.log 2 (p + 2 * p.sqrt)) ≤ ((p + 2 * p.sqrt : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hm_pos.ne'
    have hlg := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlg
  have hlog_m_nonneg : 0 ≤ Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p + 2 * p.sqrt by omega))
  have hprod_le : (Nat.log 2 (p + 2 * p.sqrt) : ℝ) * Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) ≤
      4 * (Real.log (p : ℝ)) ^ 2 / Real.log 2 := by
    calc (Nat.log 2 (p + 2 * p.sqrt) : ℝ) * Real.log ((p + 2 * p.sqrt : ℕ) : ℝ)
        ≤ (Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) / Real.log 2) *
            Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hnatlog_le hlog_m_nonneg
      _ = (Real.log ((p + 2 * p.sqrt : ℕ) : ℝ)) ^ 2 / Real.log 2 := by ring
      _ ≤ (2 * Real.log (p : ℝ)) ^ 2 / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hlog2.le
          exact pow_le_pow_left₀ hlog_m_nonneg hlog_m_le 2
      _ = 4 * (Real.log (p : ℝ)) ^ 2 / Real.log 2 := by ring
  have hsq : ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp_pos.le]
    norm_num
  have hdiv : (Real.log (p : ℝ)) ^ 2 / Real.sqrt (p : ℝ) < Real.log 2 / 8 := by
    rw [← hsq, ← div_pow]
    exact hp
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have h4 : 4 * (Real.log (p : ℝ)) ^ 2 / Real.log 2 ≤ Real.sqrt (p : ℝ) / 2 := by
    have hlt : (Real.log (p : ℝ)) ^ 2 < Real.log 2 / 8 * Real.sqrt (p : ℝ) :=
      (div_lt_iff₀ hsqrt_pos).mp hdiv
    rw [div_le_iff₀ hlog2]
    linarith
  exact hprod_le.trans h4

end OMA.Proof_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H3

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H3 :=
  OMA.Proof_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H3.main
