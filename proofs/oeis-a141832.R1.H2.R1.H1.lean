import OMAReductions.R_oeis_a141832_R1_H2_R1

namespace A141832H1Proof

open OMA.S_oeis_a141832

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks =>
    (decide (1 ≤ k) && decide (k < n) && decide (Nat.Coprime k n) &&
      decide ((quots n k).foldr max 0 ≤ 5)) && checkFrom (n + 1) ks

private lemma checkFrom_sound (n : ℕ) (ks : List ℕ) (h : checkFrom n ks = true) :
    ∀ i < ks.length, ∃ k : ℕ, 1 ≤ k ∧ k < n + i ∧ Nat.Coprime k (n + i) ∧
      (quots (n + i) k).foldr max 0 ≤ 5 := by
  induction ks generalizing n with
  | nil => intro i hi; simp at hi
  | cons k ks ih =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero =>
      simpa using (⟨k, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩ :
        ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5)
    | succ i' =>
      have hi' : i' < ks.length := by simpa using hi
      have hres := ih (n + 1) h.2 i' hi'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private lemma range_of_chunk (base n : ℕ) (ks : List ℕ)
    (hlen : ks.length = 50) (hchk : checkFrom base ks = true)
    (hlo : base ≤ n) (hhi : n < base + 50) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  have hi : n - base < ks.length := by omega
  have hres := checkFrom_sound base ks hchk (n - base) hi
  have heq : base + (n - base) = n := by omega
  rwa [heq] at hres

private def wit0 : List ℕ := [26, 27, 29, 27, 32, 29, 27, 27, 35, 33, 29, 29, 28, 31, 29, 29, 30, 29, 29, 39, 37, 31, 30, 31, 31, 41, 31, 37, 31, 41, 31, 41, 32, 33, 32, 35, 32, 33, 34, 41, 33, 37, 33, 35, 34, 37, 35, 37, 34, 53]
private def wit1 : List ℕ := [37, 35, 36, 35, 36, 37, 38, 37, 37, 59, 37, 37, 44, 37, 37, 41, 38, 39, 38, 39, 38, 41, 39, 43, 43, 47, 39, 41, 40, 41, 40, 49, 40, 41, 41, 49, 41, 57, 42, 41, 42, 43, 53, 45, 43, 43, 44, 43, 43, 43]
private def wit2 : List ℕ := [44, 47, 45, 45, 46, 45, 44, 49, 46, 49, 47, 45, 45, 47, 46, 51, 49, 47, 46, 59, 47, 47, 47, 49, 47, 49, 48, 51, 49, 61, 49, 67, 49, 53, 49, 51, 50, 53, 50, 51, 50, 51, 52, 53, 51, 53, 56, 51, 53, 71]
private def wit3 : List ℕ := [52, 53, 52, 53, 54, 53, 53, 53, 55, 53, 57, 97, 55, 55, 68, 57, 55, 55, 56, 57, 56, 57, 56, 61, 57, 57, 56, 59, 57, 59, 57, 57, 59, 69, 64, 59, 58, 59, 58, 59, 61, 61, 59, 61, 59, 73, 60, 61, 60, 61]
private def wit4 : List ℕ := [67, 61, 61, 73, 61, 67, 61, 69, 62, 101, 62, 75, 65, 67, 63, 65, 63, 63, 64, 71, 65, 65, 64, 67, 71, 65, 70, 65, 70, 71, 67, 71, 68, 67, 69, 67, 68, 67, 68, 67, 70, 67, 70, 69, 68, 71, 68, 69, 71, 71]
private def wit5 : List ℕ := [69, 83, 69, 71, 71, 71, 70, 73, 70, 71, 71, 73, 72, 91, 71, 79, 79, 79, 73, 89, 72, 73, 76, 73, 73, 79, 73, 75, 76, 91, 74, 77, 74, 75, 76, 75, 75, 77, 75, 81, 82, 77, 76, 77, 78, 77, 80, 85, 80, 77]

private lemma len0 : wit0.length = 50 := by decide
private lemma chk0 : checkFrom 151 wit0 = true := by decide
private lemma len1 : wit1.length = 50 := by decide
private lemma chk1 : checkFrom 201 wit1 = true := by decide
private lemma len2 : wit2.length = 50 := by decide
private lemma chk2 : checkFrom 251 wit2 = true := by decide
private lemma len3 : wit3.length = 50 := by decide
private lemma chk3 : checkFrom 301 wit3 = true := by decide
private lemma len4 : wit4.length = 50 := by decide
private lemma chk4 : checkFrom 351 wit4 = true := by decide
private lemma len5 : wit5.length = 50 := by decide
private lemma chk5 : checkFrom 401 wit5 = true := by decide

end A141832H1Proof

theorem OMA.solution : OMA.R_oeis_a141832_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h0 : n < 201
  · exact A141832H1Proof.range_of_chunk 151 n _ A141832H1Proof.len0 A141832H1Proof.chk0 (by omega) h0
  by_cases h1 : n < 251
  · exact A141832H1Proof.range_of_chunk 201 n _ A141832H1Proof.len1 A141832H1Proof.chk1 (by omega) h1
  by_cases h2 : n < 301
  · exact A141832H1Proof.range_of_chunk 251 n _ A141832H1Proof.len2 A141832H1Proof.chk2 (by omega) h2
  by_cases h3 : n < 351
  · exact A141832H1Proof.range_of_chunk 301 n _ A141832H1Proof.len3 A141832H1Proof.chk3 (by omega) h3
  by_cases h4 : n < 401
  · exact A141832H1Proof.range_of_chunk 351 n _ A141832H1Proof.len4 A141832H1Proof.chk4 (by omega) h4
  · exact A141832H1Proof.range_of_chunk 401 n _ A141832H1Proof.len5 A141832H1Proof.chk5 (by omega) (by omega)
