import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H2_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ k m n : ℕ, 29 ≤ k → k < 131072 → n + k ≤ m → m ≤ 5 * k →
--     Finset.lcmInterval m k ≠ Finset.lcmInterval n k

namespace OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1

private def checkLadder (lo : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => decide (lo < p ∧ 5 * p ≤ 6 * lo) && checkLadder p ps

private def lastOr (lo : ℕ) : List ℕ → ℕ
  | [] => lo
  | p :: ps => lastOr p ps

private lemma exists_prime_of_ladder {m : ℕ} :
    ∀ (L : List ℕ) (lo : ℕ),
      lo ≤ m →
      (∀ p ∈ L, Nat.Prime p) →
      checkLadder lo L = true →
      m < lastOr lo L →
      ∃ p : ℕ, Nat.Prime p ∧ m < p ∧ 5 * p ≤ 6 * m := by
  intro L
  induction L with
  | nil =>
    intro lo hlo _ _ hlt
    simp only [lastOr] at hlt
    omega
  | cons a t ih =>
    intro lo hlo hpr hchk hlt
    simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have ha : Nat.Prime a := hpr a (by simp)
    by_cases hma : m < a
    · exact ⟨a, ha, hma, by omega⟩
    · exact ih a (by omega) (fun p hp => hpr p (by simp [hp])) hchk.2 hlt

private def naguraLadder : List ℕ :=
  [31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633]

private lemma checkLadder_ok : checkLadder 29 naguraLadder = true := by decide

private lemma lastOr_ok : lastOr 29 naguraLadder = 680633 := by decide

private lemma naguraLadder_prime : ∀ p ∈ naguraLadder, Nat.Prime p := by
  intro p hp
  simp only [naguraLadder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_not_dvd_finset_lcm {p : ℕ} (hp : Nat.Prime p) :
    ∀ (s : Finset ℕ), (∀ x ∈ s, ¬ p ∣ x) → ¬ (p ∣ s.lcm id) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.lcm_empty]
    exact hp.not_dvd_one
  | @insert a s ha ih =>
    intro hall hdvd
    rw [Finset.lcm_insert] at hdvd
    have hprod : p ∣ a * s.lcm id := dvd_trans hdvd (Nat.lcm_dvd_mul a (s.lcm id))
    rcases hp.dvd_mul.mp hprod with hpa | hps
    · exact hall a (Finset.mem_insert_self a s) hpa
    · exact ih (fun x hx => hall x (Finset.mem_insert_of_mem hx)) hps

end OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro k m n hk hk_hi hnm hm_hi heq
  obtain ⟨p, hp, hmp, h5p⟩ :=
    OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1.exists_prime_of_ladder (m := m)
      OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1.naguraLadder 29
      (by omega)
      OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1.naguraLadder_prime
      OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1.checkLadder_ok
      (by rw [OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1.lastOr_ok]; omega)
  have hp_mem : p ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hmp, by omega⟩
  have hp_dvd_m : p ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hp_mem
  have hp_ndvd_n : ¬ (p ∣ Finset.lcmInterval n k) := by
    unfold Finset.lcmInterval
    apply OMA.P_Erdos677_R1_H4_R1_H2_R1_H2_R1_H1.prime_not_dvd_finset_lcm hp
    intro x hx
    rw [Finset.mem_Ioc] at hx
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [heq] at hp_dvd_m
  exact hp_ndvd_n hp_dvd_m
