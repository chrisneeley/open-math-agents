import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
import Mathlib

-- Step LegendreConjecture.legendre_conjecture.ferreira_large_n.R1.H1.R1.H2
-- Credit: @chrisneeley

namespace OMA.Proof_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H2

private lemma pow_succ_ge (q e : ℕ) (he : 1 ≤ e) :
    q ^ e + e * q ^ (e - 1) ≤ (q + 1) ^ e := by
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      have h1 : (q + 1) ^ (m + 2) = (q + 1) ^ (m + 1) * (q + 1) := by ring
      have h2 : (q ^ (m + 1) + (m + 1) * q ^ m) * (q + 1) ≤ (q + 1) ^ (m + 1) * (q + 1) :=
        Nat.mul_le_mul_right (q + 1) hih
      have h3 : q ^ (m + 2) + (m + 2) * q ^ (m + 1) ≤ (q ^ (m + 1) + (m + 1) * q ^ m) * (q + 1) := by
        have hpow : q ^ (m + 2) = q ^ (m + 1) * q := by ring
        have hpow1 : q ^ (m + 1) = q ^ m * q := by ring
        have hexp : (q ^ (m + 1) + (m + 1) * q ^ m) * (q + 1) =
            q ^ (m + 1) * q + q ^ (m + 1) + (m + 1) * (q ^ m * q) + (m + 1) * q ^ m := by ring
        rw [hexp, ← hpow, ← hpow1]
        have hsplit : (m + 2) * q ^ (m + 1) = q ^ (m + 1) + (m + 1) * q ^ (m + 1) := by ring
        omega
      exact h3.trans (h1 ▸ h2)

private lemma prime_pow_decomp {k : ℕ} (hpp : IsPrimePow k) (hnp : ¬ k.Prime) :
    k.minFac.Prime ∧ 2 ≤ k.factorization k.minFac ∧ k.minFac ^ (k.factorization k.minFac) = k := by
  rw [isPrimePow_nat_iff] at hpp
  rcases hpp with ⟨q, e, hq, he, rfl⟩
  have hge2 : 2 ≤ e := by
    by_contra hlt
    have he1 : e = 1 := by omega
    subst he1
    simp at hnp
    exact hnp hq
  have hmin : (q ^ e).minFac = q := by
    have hgt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
    have hmp : (q ^ e).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (q ^ e).minFac ∣ q := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ e))
    exact (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one
  have hfac : (q ^ e).factorization q = e := by
    rw [hq.factorization_pow, Finsupp.single_eq_same]
  rw [hmin, hfac]
  exact ⟨hq, hge2, rfl⟩

theorem main : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H2 := by
  intro p
  let S := (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
  let T := Finset.Icc 1 (Nat.log 2 (p + 2 * p.sqrt))
  have hcardT : T.card = Nat.log 2 (p + 2 * p.sqrt) := by
    simp [T]
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn (fun k => k.factorization k.minFac) ?_ ?_
  · intro k hk
    dsimp only
    have hk_mem := Finset.mem_filter.mp hk
    have hIoc := Finset.mem_Ioc.mp hk_mem.1
    obtain ⟨hq, he2, hpow⟩ := prime_pow_decomp hk_mem.2.1 hk_mem.2.2
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    have h2le : 2 ^ (k.factorization k.minFac) ≤ k.minFac ^ (k.factorization k.minFac) :=
      Nat.pow_le_pow_left hq.two_le _
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have h1 := Finset.mem_filter.mp hk₁
    have h2 := Finset.mem_filter.mp hk₂
    have hIoc1 := Finset.mem_Ioc.mp h1.1
    have hIoc2 := Finset.mem_Ioc.mp h2.1
    obtain ⟨hq1, he1, hpow1⟩ := prime_pow_decomp h1.2.1 h1.2.2
    obtain ⟨hq2, he2, hpow2⟩ := prime_pow_decomp h2.2.1 h2.2.2
    set e := k₁.factorization k₁.minFac
    have heq' : k₂.factorization k₂.minFac = e := heq.symm
    rw [heq'] at hpow2
    set q₁ := k₁.minFac
    set q₂ := k₂.minFac
    suffices hqeq : q₁ = q₂ by
      rw [← hpow1, ← hpow2, hqeq]
    by_contra hne
    have hstep : ∀ a b : ℕ, 2 ≤ a → a < b → p < a ^ e → b ^ e ≤ p + 2 * p.sqrt → False := by
      intro a b ha hab hgt hle
      have hsq_gt : p < (a ^ (e - 1)) ^ 2 := by
        have h2e : e ≤ 2 * (e - 1) := by omega
        calc p < a ^ e := hgt
          _ ≤ a ^ (2 * (e - 1)) := Nat.pow_le_pow_right (by omega) h2e
          _ = (a ^ (e - 1)) ^ 2 := by rw [pow_mul']
      have hsqrt_lt : p.sqrt < a ^ (e - 1) := by
        by_contra hle'
        push Not at hle'
        have hsq1 : (a ^ (e - 1)) ^ 2 ≤ p.sqrt ^ 2 := Nat.pow_le_pow_left hle' 2
        have hsq2 : p.sqrt ^ 2 ≤ p := by simpa [sq] using Nat.sqrt_le p
        omega
      have hpow_b : (a + 1) ^ e ≤ b ^ e := Nat.pow_le_pow_left (by omega) e
      have hbin : a ^ e + e * a ^ (e - 1) ≤ (a + 1) ^ e := pow_succ_ge a e (by omega)
      have he_mul : 2 * a ^ (e - 1) ≤ e * a ^ (e - 1) := Nat.mul_le_mul_right _ he1
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstep q₁ q₂ hq1.two_le hlt (by omega) (by omega)
    · exact hstep q₂ q₁ hq2.two_le hgt (by omega) (by omega)

end OMA.Proof_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H2

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H2 :=
  OMA.Proof_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H2.main
