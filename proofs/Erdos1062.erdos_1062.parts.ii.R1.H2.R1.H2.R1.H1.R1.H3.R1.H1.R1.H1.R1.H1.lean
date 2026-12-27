import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Step Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @chrisneeley

open scoped Classical

private lemma eq_of_zpow_bounds {c x v : ℚ} (hc : 1 ≤ c) (hx : 0 < x) {a k : ℤ}
    (ha1 : c ^ a * x ≤ v) (ha2 : v < c ^ (a + 1) * x)
    (hk1 : c ^ k * x ≤ v) (hk2 : v < c ^ (k + 1) * x) : a = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : c ^ (a + 1) ≤ c ^ k := zpow_le_zpow_right₀ hc (by omega)
    nlinarith only [hle, ha2, hk1, hx]
  · have hge : c ^ (k + 1) ≤ c ^ a := zpow_le_zpow_right₀ hc (by omega)
    nlinarith only [hge, ha1, hk2, hx]

private lemma no_zpow_band {c x lo hi : ℚ} (hc : 1 ≤ c) (hx : 0 < x) (k : ℤ)
    (hlo : c ^ k * x ≤ lo) (hhi : hi < c ^ (k + 1) * x) :
    ¬ (∃ i : ℤ, c ^ i * x ≤ hi ∧ lo < c ^ i * x) := by
  rintro ⟨i, hi1, hi2⟩
  by_cases h : i ≤ k
  · have hle : c ^ i ≤ c ^ k := zpow_le_zpow_right₀ hc h
    nlinarith only [hle, hlo, hi2, hx]
  · have hge : c ^ (k + 1) ≤ c ^ i := zpow_le_zpow_right₀ hc (by omega)
    nlinarith only [hge, hhi, hi1, hx]

private lemma no_j_band {y v : ℚ} (hy : 0 < y) (k : ℤ)
    (hlo : 12 * (3 : ℚ) ^ k * y ≤ 5 * v) (hhi : v < 2 * (3 : ℚ) ^ (k + 1) * y) :
    ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ v ∧ 5 * v < 12 * (3 : ℚ) ^ j * y) := by
  rintro ⟨j, hj1, hj2⟩
  by_cases h : j ≤ k
  · have hle : (3 : ℚ) ^ j ≤ (3 : ℚ) ^ k := zpow_le_zpow_right₀ (by norm_num) h
    nlinarith only [hle, hlo, hj2, hy]
  · have hge : (3 : ℚ) ^ (k + 1) ≤ (3 : ℚ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
    nlinarith only [hge, hhi, hj1, hy]

private lemma tg_eval {x y v : ℚ} {e : Bool} {d : ℤ} {p4 : Bool}
    (hx : 0 < x) (hy : 0 < y)
    (htg : ∃ a b : ℤ, (4 : ℚ) ^ a * x ≤ v ∧ v < (4 : ℚ) ^ (a + 1) * x ∧
      (3 : ℚ) ^ b * y ≤ v ∧ v < (3 : ℚ) ^ (b + 1) * y ∧
      p4 = decide (2 * (4 : ℚ) ^ a * x ≤ v) ∧
      d = a + b + (if 2 * (4 : ℚ) ^ a * x ≤ v ∧ 2 * (3 : ℚ) ^ b * y ≤ v then 1 else 0) -
        (if e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * v ∧ 4 * v < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ v ∧ 5 * v < 12 * (3 : ℚ) ^ j * y) then 1 else 0))
    (ka kb : ℤ)
    (ha1 : (4 : ℚ) ^ ka * x ≤ v) (ha2 : v < (4 : ℚ) ^ (ka + 1) * x)
    (hb1 : (3 : ℚ) ^ kb * y ≤ v) (hb2 : v < (3 : ℚ) ^ (kb + 1) * y) :
    p4 = decide (2 * (4 : ℚ) ^ ka * x ≤ v) ∧
    d = ka + kb + (if 2 * (4 : ℚ) ^ ka * x ≤ v ∧ 2 * (3 : ℚ) ^ kb * y ≤ v then 1 else 0) -
      (if e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * v ∧ 4 * v < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ v ∧ 5 * v < 12 * (3 : ℚ) ^ j * y) then 1 else 0) := by
  obtain ⟨a, b, h1, h2, h3, h4, hp, hd⟩ := htg
  have ha : a = ka := eq_of_zpow_bounds (by norm_num) hx h1 h2 ha1 ha2
  have hb : b = kb := eq_of_zpow_bounds (by norm_num) hy h3 h4 hb1 hb2
  subst ha; subst hb
  exact ⟨hp, hd⟩

private lemma sc_true_impossible {x y w : ℚ} {q : Bool} {d : ℤ}
    (hx : 0 < x) (hy : 0 < y)
    (hsc : ∃ u v : ℤ, u + v + (if q then 1 else 0) = d ∧
      (4 : ℚ) ^ u * x ≤ (if q then w / 2 else w) ∧ (if q then w / 2 else w) < (4 : ℚ) ^ (u + 1) * x ∧
      (3 : ℚ) ^ v * y ≤ (if q then w / 2 else w) ∧ (if q then w / 2 else w) < (3 : ℚ) ^ (v + 1) * y)
    (ku kv : ℤ) (hsum : ku + kv + 1 < d)
    (hu : w / 2 < (4 : ℚ) ^ (ku + 1) * x) (hv : w / 2 < (3 : ℚ) ^ (kv + 1) * y) :
    q = false := by
  cases q with
  | false => rfl
  | true =>
    obtain ⟨u, v, huv, hu1, _, hv1, _⟩ := hsc
    simp only [↓reduceIte] at huv hu1 hv1
    have hu_le : u ≤ ku := by
      by_contra h
      have hge : (4 : ℚ) ^ (ku + 1) ≤ (4 : ℚ) ^ u := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hge, hu, hu1, hx]
    have hv_le : v ≤ kv := by
      by_contra h
      have hge : (3 : ℚ) ^ (kv + 1) ≤ (3 : ℚ) ^ v := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hge, hv, hv1, hy]
    omega

private lemma sc_false_impossible {x y w : ℚ} {q : Bool} {d : ℤ}
    (hx : 0 < x) (hy : 0 < y)
    (hsc : ∃ u v : ℤ, u + v + (if q then 1 else 0) = d ∧
      (4 : ℚ) ^ u * x ≤ (if q then w / 2 else w) ∧ (if q then w / 2 else w) < (4 : ℚ) ^ (u + 1) * x ∧
      (3 : ℚ) ^ v * y ≤ (if q then w / 2 else w) ∧ (if q then w / 2 else w) < (3 : ℚ) ^ (v + 1) * y)
    (ku kv : ℤ) (hsum : ku + kv < d)
    (hu : w < (4 : ℚ) ^ (ku + 1) * x) (hv : w < (3 : ℚ) ^ (kv + 1) * y) :
    q = true := by
  cases q with
  | true => rfl
  | false =>
    obtain ⟨u, v, huv, hu1, _, hv1, _⟩ := hsc
    simp only [Bool.false_eq_true, ↓reduceIte] at huv hu1 hv1
    have hu_le : u ≤ ku := by
      by_contra h
      have hge : (4 : ℚ) ^ (ku + 1) ≤ (4 : ℚ) ^ u := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hge, hu, hu1, hx]
    have hv_le : v ≤ kv := by
      by_contra h
      have hge : (3 : ℚ) ^ (kv + 1) ≤ (3 : ℚ) ^ v := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hge, hv, hv1, hy]
    omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro e x y hxlo hxhi hylo hyhi ⟨s, hs, d0, p40, htg0, hno⟩
  have hxpos : 0 < x := by linarith only [hxlo]
  have hypos : 0 < y := by linarith only [hylo]
  have ⟨_, hd0⟩ := tg_eval hxpos hypos htg0 0 0
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  obtain ⟨d10, p410, htg10, _, hs10_le, _, hgr10⟩ := hs 1 0 (by omega) (by omega)
  obtain ⟨_, _, _, _, hs01_le, _, _⟩ := hs 0 1 (by omega) (by omega)
  norm_num at hs10_le hs01_le
  -- Compute d10 = -2, p410 = true everywhere on the box
  have ⟨hp410, hd10⟩ := tg_eval hxpos hypos htg10 (-1) (-1)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hp410_eq : p410 = true := by
    rw [hp410]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  have hc10 : ¬ (2 * (4 : ℚ) ^ (-1 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-1 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 0)) := by
    norm_num; intro _; linarith only [hylo]
  have hnoJ10 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-2) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop10 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoJ10 h.2.2
  rw [if_neg hc10, if_neg hdrop10] at hd10
  have hd10_eq : d10 = -2 := by omega
  subst hd10_eq; subst hp410_eq
  -- Split on whether d0 = 0 or d0 = 1
  by_cases hd0_zero : d0 = 0
  · subst hd0_zero
    by_cases hy37 : (3 / 7 : ℚ) < y
    · -- Subcase 1a: d0 = 0 and y > 3/7 -> q = (s (1, 0)).1 works with w = 1 (false) or w = 6/7 (true)
      cases hq : (s (1, 0)).1
      · have hlb : max (3 / 4 * (1 : ℚ))
            (max ((if false = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
                 ((if false = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 1 := by
          rw [hq]; apply max_le (by norm_num); apply max_le
          · norm_num; linarith only [hs10_le]
          · split_ifs <;> linarith only [hs01_le]
        exact hno false 1 hlb (le_refl 1)
          ⟨0, 0, by simp,
            by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
            by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
      · have hlb : max (3 / 4 * (1 : ℚ))
            (max ((if true = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
                 ((if true = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 6 / 7 := by
          rw [hq]; apply max_le (by norm_num); apply max_le
          · norm_num; linarith only [hs10_le]
          · split_ifs <;> linarith only [hs01_le]
        exact hno true (6 / 7) hlb (by norm_num)
          ⟨0, -1, by simp,
            by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
            by norm_num; linarith only [hyhi], by norm_num; linarith only [hy37]⟩
    · -- Subcase 1b: d0 = 0 and y <= 3/7 -> drop0 must be true, so x <= 5/16 and 5/12 < y <= 3/7
      have hy37' : y ≤ 3 / 7 := le_of_not_gt hy37
      have hc3 : 2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1 := by
        norm_num; constructor <;> linarith only [hxhi, hy37']
      rw [if_pos hc3] at hd0
      have hdrop0 : e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y) := by
        by_contra h
        rw [if_neg h] at hd0; omega
      obtain ⟨_, ⟨i0, hi01, hi02⟩, ⟨j0, hj01, hj02⟩⟩ := hdrop0
      have hx516 : x ≤ 5 / 16 := by
        have hi2 : i0 = 2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (4 : ℚ) ^ i0 ≤ (4 : ℚ) ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            norm_num at hle hi02; nlinarith only [hle, hi02, hxhi, hxpos]
          · have hge : (4 : ℚ) ^ (3 : ℤ) ≤ (4 : ℚ) ^ i0 := zpow_le_zpow_right₀ (by norm_num) (by omega)
            norm_num at hge hi01; nlinarith only [hge, hi01, hxlo, hxpos]
        subst hi2; norm_num at hi01; linarith only [hi01]
      have hy512 : 5 / 12 < y := by
        have hj0 : j0 = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (3 : ℚ) ^ j0 ≤ (3 : ℚ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            norm_num at hle hj02; nlinarith only [hle, hj02, hy37', hypos]
          · have hge : (3 : ℚ) ^ (1 : ℤ) ≤ (3 : ℚ) ^ j0 := zpow_le_zpow_right₀ (by norm_num) (by omega)
            norm_num at hge hj01; nlinarith only [hge, hj01, hylo, hypos]
        subst hj0; norm_num at hj02; linarith only [hj02]
      -- (2, 0): d = -4, so (s (2, 0)).1 = true
      obtain ⟨d20, _, htg20, _, hs20_le, hsc20, _⟩ := hs 2 0 (by omega) (by omega)
      have ⟨_, hd20⟩ := tg_eval hxpos hypos htg20 (-2) (-3)
        (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
        (by norm_num; linarith only [hy37']) (by norm_num; linarith only [hy512])
      have hc20 : 2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0) := by
        norm_num; constructor <;> linarith only [hx516, hy37']
      have hnoI20 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) :=
        no_zpow_band (by norm_num) hxpos (-1) (by norm_num; linarith only [hx516]) (by norm_num; linarith only [hxlo])
      have hdrop20 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
          (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
        fun h => hnoI20 h.2.1
      rw [if_pos hc20, if_neg hdrop20] at hd20
      have hd20_eq : d20 = -4 := by omega
      subst hd20_eq; norm_num at hs20_le
      have hs20_t : (s (2, 0)).1 = true :=
        sc_false_impossible hxpos hypos hsc20 (-2) (-3) (by omega)
          (by norm_num; linarith only [hs20_le, hxlo]) (by norm_num; linarith only [hs20_le, hy512])
      -- (2, 1): d = -7, so (s (2, 1)).1 = false
      obtain ⟨d21, _, htg21, _, hs21_le, hsc21, _⟩ := hs 2 1 (by omega) (by omega)
      have ⟨_, hd21⟩ := tg_eval hxpos hypos htg21 (-3) (-4)
        (by norm_num; linarith only [hx516]) (by norm_num; linarith only [hxlo])
        (by norm_num; linarith only [hy37']) (by norm_num; linarith only [hy512])
      have hc21 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 1)) := by
        norm_num; intro h1; linarith only [h1, hxlo]
      have hnoI21 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
        no_zpow_band (by norm_num) hxpos (-2) (by norm_num; linarith only [hx516]) (by norm_num; linarith only [hxlo])
      have hdrop21 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
          (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
        fun h => hnoI21 h.2.1
      rw [if_neg hc21, if_neg hdrop21] at hd21
      have hd21_eq : d21 = -7 := by omega
      subst hd21_eq; norm_num at hs21_le
      have hs21_f : (s (2, 1)).1 = false :=
        sc_true_impossible hxpos hypos hsc21 (-4) (-5) (by omega)
          (by norm_num; linarith only [hs21_le, hxlo]) (by norm_num; linarith only [hs21_le, hy512])
      -- (1, 1): d = -5, (s (1, 1)).1 = false, and (s (1, 1)).2 <= 1/36
      obtain ⟨_, _, _, _, hs12_le, _, _⟩ := hs 1 2 (by omega) (by omega)
      norm_num at hs12_le
      obtain ⟨d11, _, htg11, _, hs11_le, hsc11, hgr11⟩ := hs 1 1 (by omega) (by omega)
      have ⟨_, hd11⟩ := tg_eval hxpos hypos htg11 (-2) (-3)
        (by norm_num; linarith only [hx516]) (by norm_num; linarith only [hxlo])
        (by norm_num; linarith only [hy37']) (by norm_num; linarith only [hy512])
      have hc11 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 1)) := by
        norm_num; intro h1; linarith only [h1, hxlo]
      have hnoI11 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
        no_zpow_band (by norm_num) hxpos (-1) (by norm_num; linarith only [hx516]) (by norm_num; linarith only [hxlo])
      have hdrop11 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧
          (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
        fun h => hnoI11 h.2.1
      rw [if_neg hc11, if_neg hdrop11] at hd11
      have hd11_eq : d11 = -5 := by omega
      subst hd11_eq; norm_num at hs11_le
      have hs11_f : (s (1, 1)).1 = false :=
        sc_true_impossible hxpos hypos hsc11 (-3) (-4) (by omega)
          (by norm_num; linarith only [hs11_le, hxlo]) (by norm_num; linarith only [hs11_le, hy512])
      have hs11_le36 : (s (1, 1)).2 ≤ 1 / 36 := by
        have ⟨_, hmin11, _⟩ := hgr11 (by omega)
        rw [hs11_f] at hmin11
        have hlb11 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 1) : ℚ))
            (max ((if false = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)
                 ((if false = (s (1, 2)).1 then (4 : ℚ) else 6) * (s (1, 2)).2)) ≤ 1 / 36 := by
          rw [hs21_f]; apply max_le (by norm_num); apply max_le
          · norm_num; linarith only [hs21_le]
          · split_ifs <;> linarith only [hs12_le]
        exact hmin11 (1 / 36) hlb11
          ⟨-2, -3, by simp,
            by norm_num; linarith only [hx516], by norm_num; linarith only [hxlo],
            by norm_num; linarith only [hy37'], by norm_num; linarith only [hy512]⟩
      -- Now at (0, 0), q = false, w = 1 works!
      have hlb0 : max (3 / 4 * (1 : ℚ))
          (max ((if false = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
               ((if false = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 1 := by
        apply max_le (by norm_num); apply max_le
        · cases hq : (s (1, 0)).1
          · simp only [↓reduceIte]; linarith only [hs10_le]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have ⟨_, hmin10, _⟩ := hgr10 (by omega)
            rw [hq] at hmin10
            have hlb10 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 0) : ℚ))
                (max ((if true = (s (2, 0)).1 then (4 : ℚ) else 6) * (s (2, 0)).2)
                     ((if true = (s (1, 1)).1 then (4 : ℚ) else 6) * (s (1, 1)).2)) ≤ 1 / 6 := by
              rw [hs20_t, hs11_f]; apply max_le (by norm_num); apply max_le
              · norm_num; linarith only [hs20_le]
              · norm_num; linarith only [hs11_le36]
            have hle16 : (s (1, 0)).2 ≤ 1 / 6 := hmin10 (1 / 6) hlb10
              ⟨-1, -2, by simp,
                by norm_num; linarith only [hx516], by norm_num; linarith only [hxlo],
                by norm_num; linarith only [hy37'], by norm_num; linarith only [hy512]⟩
            linarith only [hle16]
        · split_ifs <;> linarith only [hs01_le]
      exact hno false 1 hlb0 (le_refl 1)
        ⟨0, 0, by simp,
          by norm_num; linarith only [hx516], by norm_num; linarith only [hxlo],
          by norm_num; linarith only [hy37'], by norm_num; linarith only [hy512]⟩
  · -- Case 2: d0 ≠ 0 -> must have y <= 1/2 and d0 = 1
    have hyhalf : y ≤ 1 / 2 := by
      by_contra h
      have hgt : (1 / 2 : ℚ) < y := lt_of_not_ge h
      have hc3 : ¬ (2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1) := by
        norm_num; intro _; linarith only [hgt]
      have hnoJ0 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y) :=
        no_j_band hypos (-1) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hgt])
      have hdrop0 : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := fun hh => hnoJ0 hh.2.2
      rw [if_neg hc3, if_neg hdrop0] at hd0
      exact hd0_zero (by omega)
    have hc3 : 2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1 := by
      norm_num; constructor <;> linarith only [hxhi, hyhalf]
    rw [if_pos hc3] at hd0
    have hd0_one : d0 = 1 := by
      split_ifs at hd0 <;> omega
    subst hd0_one
    obtain ⟨d20, _, htg20, _, hs20_le, hsc20, _⟩ := hs 2 0 (by omega) (by omega)
    obtain ⟨d11, p411, htg11, _, hs11_le, _, hgr11⟩ := hs 1 1 (by omega) (by omega)
    norm_num at hs20_le hs11_le
    -- If (s (2, 0)).1 = true, then greedy at (1, 0) forces (s (1, 0)).1 = true -> done!
    cases h20 : (s (2, 0)).1
    · -- (s (2, 0)).1 = false: must have y <= 9/25
      have hy925 : y ≤ 9 / 25 := by
        by_contra h
        have hgt : (9 / 25 : ℚ) < y := lt_of_not_ge h
        have ⟨_, hd20⟩ := tg_eval hxpos hypos htg20 (-2) (-3)
          (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
          (by norm_num; linarith only [hyhalf]) (by norm_num; linarith only [hgt])
        have hc20 : 2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0) := by
          norm_num; constructor <;> linarith only [hxhi, hyhalf]
        have hnoI20 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) :=
          no_zpow_band (by norm_num) hxpos (-1) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
        have hdrop20 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
            (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
            (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
          fun hh => hnoI20 hh.2.1
        rw [if_pos hc20, if_neg hdrop20] at hd20
        have hd20_eq : d20 = -4 := by omega
        subst hd20_eq
        have ht : (s (2, 0)).1 = true :=
          sc_false_impossible hxpos hypos hsc20 (-2) (-3) (by omega)
            (by norm_num; linarith only [hs20_le, hxlo]) (by norm_num; linarith only [hs20_le, hgt])
        rw [h20] at ht; exact Bool.false_ne_true ht
      -- Now y <= 9/25: (2, 1) has d = -7 -> (s (2, 1)).1 = false -> greedy at (1, 1) forces (s (1, 1)).1 = false
      obtain ⟨d21, _, htg21, _, hs21_le, hsc21, _⟩ := hs 2 1 (by omega) (by omega)
      obtain ⟨_, _, _, _, hs12_le, _, _⟩ := hs 1 2 (by omega) (by omega)
      norm_num at hs21_le hs12_le
      have ⟨_, hd21⟩ := tg_eval hxpos hypos htg21 (-3) (-4)
        (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
        (by norm_num; linarith only [hy925]) (by norm_num; linarith only [hylo])
      have hc21 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 1)) := by
        norm_num; intro h1; linarith only [h1, hxlo]
      have hnoI21 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
        no_zpow_band (by norm_num) hxpos (-2) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
      have hdrop21 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
          (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
        fun h => hnoI21 h.2.1
      rw [if_neg hc21, if_neg hdrop21] at hd21
      have hd21_eq : d21 = -7 := by omega
      subst hd21_eq
      have hs21_f : (s (2, 1)).1 = false :=
        sc_true_impossible hxpos hypos hsc21 (-4) (-5) (by omega)
          (by norm_num; linarith only [hs21_le, hxlo]) (by norm_num; linarith only [hs21_le, hylo])
      have ⟨hp411, hd11⟩ := tg_eval hxpos hypos htg11 (-2) (-3)
        (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
        (by norm_num; linarith only [hy925]) (by norm_num; linarith only [hylo])
      have hc411 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 1)) := by norm_num; linarith only [hxlo]
      have hp411_eq : p411 = false := by rw [hp411]; exact decide_eq_false hc411
      have hc11 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 1)) :=
        fun h => hc411 h.1
      have hnoI11 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
        no_zpow_band (by norm_num) hxpos (-1) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
      have hdrop11 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧
          (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
          (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
        fun h => hnoI11 h.2.1
      rw [if_neg hc11, if_neg hdrop11] at hd11
      have hd11_eq : d11 = -5 := by omega
      subst hd11_eq; subst hp411_eq
      have hs11_f : (s (1, 1)).1 = false := by
        by_contra hne
        have ⟨_, _, hfail⟩ := hgr11 (by omega)
        have hlb11 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 1) : ℚ))
            (max ((if false = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)
                 ((if false = (s (1, 2)).1 then (4 : ℚ) else 6) * (s (1, 2)).2)) ≤ 1 / 35 := by
          rw [hs21_f]; apply max_le (by norm_num); apply max_le
          · norm_num; linarith only [hs21_le]
          · split_ifs <;> linarith only [hs12_le]
        exact hfail hne (1 / 35) hlb11 (by norm_num)
          ⟨-2, -3, by simp,
            by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
            by norm_num; linarith only [hy925], by norm_num; linarith only [hylo]⟩
      have hlb0 : max (3 / 4 * (1 : ℚ))
          (max ((if true = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
               ((if true = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 1 := by
        apply max_le (by norm_num); apply max_le
        · cases hq : (s (1, 0)).1
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have ⟨_, hmin10, _⟩ := hgr10 (by omega)
            rw [hq] at hmin10
            have hlb10 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 0) : ℚ))
                (max ((if false = (s (2, 0)).1 then (4 : ℚ) else 6) * (s (2, 0)).2)
                     ((if false = (s (1, 1)).1 then (4 : ℚ) else 6) * (s (1, 1)).2)) ≤ 1 / 6 := by
              rw [h20, hs11_f]; apply max_le (by norm_num); apply max_le
              · norm_num; linarith only [hs20_le]
              · norm_num; linarith only [hs11_le]
            have hle16 : (s (1, 0)).2 ≤ 1 / 6 := hmin10 (1 / 6) hlb10
              ⟨-1, -1, by simp,
                by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
                by norm_num; linarith only [hy925], by norm_num; linarith only [hylo]⟩
            linarith only [hle16]
          · simp only [↓reduceIte]; linarith only [hs10_le]
        · split_ifs <;> linarith only [hs01_le]
      exact hno true 1 hlb0 (le_refl 1)
        ⟨0, 0, by simp,
          by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
          by norm_num; linarith only [hy925], by norm_num; linarith only [hylo]⟩
    · -- (s (2, 0)).1 = true: greedy at (1, 0) forces (s (1, 0)).1 = true
      have hs10_t : (s (1, 0)).1 = true := by
        by_contra hne
        have ⟨_, _, hfail⟩ := hgr10 (by omega)
        have hlb10 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 0) : ℚ))
            (max ((if true = (s (2, 0)).1 then (4 : ℚ) else 6) * (s (2, 0)).2)
                 ((if true = (s (1, 1)).1 then (4 : ℚ) else 6) * (s (1, 1)).2)) ≤ 1 / 5 := by
          rw [h20]; apply max_le (by norm_num); apply max_le
          · norm_num; linarith only [hs20_le]
          · split_ifs <;> linarith only [hs11_le]
        exact hfail hne (1 / 5) hlb10 (by norm_num)
          ⟨-1, -2, by simp,
            by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
            by norm_num; linarith only [hyhalf], by norm_num; linarith only [hylo]⟩
      have hlb0 : max (3 / 4 * (1 : ℚ))
          (max ((if true = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
               ((if true = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 1 := by
        rw [hs10_t]; apply max_le (by norm_num); apply max_le
        · norm_num; linarith only [hs10_le]
        · split_ifs <;> linarith only [hs01_le]
      exact hno true 1 hlb0 (le_refl 1)
        ⟨0, 0, by simp,
          by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
          by norm_num; linarith only [hyhalf], by norm_num; linarith only [hylo]⟩
