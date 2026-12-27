import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2
-- Credit: @chrisneeley

open scoped Classical

private lemma eq_of_zpow_bounds {c x v : ℚ} (hc : 1 ≤ c) (hx : 0 < x) {a k : ℤ}
    (ha1 : c ^ a * x ≤ v) (ha2 : v < c ^ (a + 1) * x)
    (hk1 : c ^ k * x ≤ v) (hk2 : v < c ^ (k + 1) * x) : a = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : c ^ (a + 1) ≤ c ^ k := zpow_le_zpow_right₀ hc (by omega)
    nlinarith
  · have hge : c ^ (k + 1) ≤ c ^ a := zpow_le_zpow_right₀ hc (by omega)
    nlinarith

private lemma no_zpow_band {c x lo hi : ℚ} (hc : 1 ≤ c) (hx : 0 < x) (k : ℤ)
    (hlo : c ^ k * x ≤ lo) (hhi : hi < c ^ (k + 1) * x) :
    ¬ (∃ i : ℤ, c ^ i * x ≤ hi ∧ lo < c ^ i * x) := by
  rintro ⟨i, hi1, hi2⟩
  by_cases h : i ≤ k
  · have hle : c ^ i ≤ c ^ k := zpow_le_zpow_right₀ hc h
    nlinarith
  · have hge : c ^ (k + 1) ≤ c ^ i := zpow_le_zpow_right₀ hc (by omega)
    nlinarith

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
      nlinarith
    have hv_le : v ≤ kv := by
      by_contra h
      have hge : (3 : ℚ) ^ (kv + 1) ≤ (3 : ℚ) ^ v := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith
    omega

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro e x y hxlo hxhi hylo hyhi ⟨s, hs, d0, p40, htg0, hno⟩
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have ⟨_, hd0⟩ := tg_eval hxpos hypos htg0 0 0
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hnoI0 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) :=
    no_zpow_band (by norm_num) hxpos 1 (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨d10, p410, htg10, _, hs10_le, hsc10, hgr10⟩ := hs 1 0 (by omega) (by omega)
  obtain ⟨_, _, _, _, hs01_le, _, _⟩ := hs 0 1 (by omega) (by omega)
  norm_num at hs10_le hs01_le
  by_cases hyhalf : (1 / 2 : ℚ) < y
  · have hc3 : ¬ (2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1) := by
      norm_num; intro _; linarith
    have hdrop : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := fun h => hnoI0 h.2.1
    rw [if_neg hc3, if_neg hdrop] at hd0
    have hd0_eq : d0 = 0 := by omega
    subst hd0_eq
    have hlb : max (3 / 4 * (1 : ℚ))
        (max ((if (s (1, 0)).1 = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
             ((if (s (1, 0)).1 = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 1 := by
      apply max_le (by norm_num)
      apply max_le
      · simp; linarith
      · split_ifs <;> linarith
    apply hno (s (1, 0)).1 1 hlb (le_refl 1)
    cases hq : (s (1, 0)).1
    · exact ⟨0, 0, by simp, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨0, -1, by simp, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
  · have hyhalf' : y ≤ 1 / 2 := le_of_not_gt hyhalf
    have hc3 : 2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1 := by
      norm_num; constructor <;> linarith
    have hdrop : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := fun h => hnoI0 h.2.1
    rw [if_pos hc3, if_neg hdrop] at hd0
    have hd0_eq : d0 = 1 := by omega
    subst hd0_eq
    -- Step A: (3, 0) has d = -7, so (s (3, 0)).1 = false
    obtain ⟨d30, _, htg30, _, hs30_le, hsc30, _⟩ := hs 3 0 (by omega) (by omega)
    have ⟨_, hd30⟩ := tg_eval hxpos hypos htg30 (-3) (-4)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    have hc30 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 0)) := by
      norm_num; intro h1; linarith
    have hnoI30 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 0)) < (4 : ℚ) ^ i * x) :=
      no_zpow_band (by norm_num) hxpos (-2) (by norm_num; linarith) (by norm_num; linarith)
    have hdrop30 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧
        (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
      fun h => hnoI30 h.2.1
    rw [if_neg hc30, if_neg hdrop30] at hd30
    have hd30_eq : d30 = -7 := by omega
    subst hd30_eq
    norm_num at hs30_le
    have hs30_f : (s (3, 0)).1 = false :=
      sc_true_impossible hxpos hypos hsc30 (-4) (-5) (by omega) (by norm_num; linarith) (by norm_num; linarith)
    -- Step B: (2, 0) has d = -5, p4 = false, so (s (2, 0)).1 = false
    obtain ⟨_, _, _, _, hs21_le, _, _⟩ := hs 2 1 (by omega) (by omega)
    norm_num at hs21_le
    obtain ⟨d20, p420, htg20, _, hs20_le, _, hgr20⟩ := hs 2 0 (by omega) (by omega)
    have ⟨hp420, hd20⟩ := tg_eval hxpos hypos htg20 (-2) (-3)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    have hc420 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0)) := by norm_num; linarith
    have hp420_eq : p420 = false := by rw [hp420]; exact decide_eq_false hc420
    have hnoI20 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) :=
      no_zpow_band (by norm_num) hxpos (-1) (by norm_num; linarith) (by norm_num; linarith)
    have hdrop20 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
        (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
      fun h => hnoI20 h.2.1
    have hc20 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0)) :=
      fun h => hc420 h.1
    rw [if_neg hc20, if_neg hdrop20] at hd20
    have hd20_eq : d20 = -5 := by omega
    subst hd20_eq; subst hp420_eq
    norm_num at hs20_le
    have hs20_f : (s (2, 0)).1 = false := by
      by_contra hne
      have ⟨_, _, hfail⟩ := hgr20 (by omega)
      have hlb20 : max (3 / 4 * (1 / (5 ^ 2 * 7 ^ 0) : ℚ))
          (max ((if false = (s (3, 0)).1 then (4 : ℚ) else 6) * (s (3, 0)).2)
               ((if false = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)) ≤ 1 / 25 := by
        rw [hs30_f]
        apply max_le (by norm_num)
        apply max_le
        · norm_num; linarith
        · split_ifs <;> linarith
      exact hfail hne (1 / 25) hlb20 (by norm_num)
        ⟨-2, -3, by simp, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
    -- Step C: (1, 1) has d = -5, so (s (1, 1)).1 = false
    obtain ⟨d11, _, htg11, _, hs11_le, hsc11, _⟩ := hs 1 1 (by omega) (by omega)
    have ⟨_, hd11⟩ := tg_eval hxpos hypos htg11 (-2) (-3)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    have hc11 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 1)) := by
      norm_num; intro h1; linarith
    have hnoI11 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
      no_zpow_band (by norm_num) hxpos (-1) (by norm_num; linarith) (by norm_num; linarith)
    have hdrop11 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧
        (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
      fun h => hnoI11 h.2.1
    rw [if_neg hc11, if_neg hdrop11] at hd11
    have hd11_eq : d11 = -5 := by omega
    subst hd11_eq
    norm_num at hs11_le
    have hs11_f : (s (1, 1)).1 = false :=
      sc_true_impossible hxpos hypos hsc11 (-3) (-4) (by omega) (by norm_num; linarith) (by norm_num; linarith)
    -- Step D: (1, 0) has d = -2, so if (s (1, 0)).1 = false then (s (1, 0)).2 <= 1/6
    have ⟨_, hd10⟩ := tg_eval hxpos hypos htg10 (-1) (-1)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    have hc10 : ¬ (2 * (4 : ℚ) ^ (-1 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-1 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 0)) := by
      norm_num; intro _; linarith
    have hnoJ10 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y) := by
      rintro ⟨j, hj1, hj2⟩
      by_cases hj : j ≤ -2
      · have hle : (3 : ℚ) ^ j ≤ (3 : ℚ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj
        have h3 : (0 : ℚ) ≤ (3 : ℚ) ^ j := by positivity
        norm_num at hle hj2; nlinarith only [hle, hj2, hyhalf', hypos, h3]
      · have hge : (3 : ℚ) ^ (-1 : ℤ) ≤ (3 : ℚ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at hge hj1; nlinarith only [hge, hj1, hylo, hypos]
    have hdrop10 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧
        (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
      fun h => hnoJ10 h.2.2
    rw [if_neg hc10, if_neg hdrop10] at hd10
    have hd10_eq : d10 = -2 := by omega
    subst hd10_eq
    have hlb0 : max (3 / 4 * (1 : ℚ))
        (max ((if true = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
             ((if true = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 1 := by
      apply max_le (by norm_num)
      apply max_le
      · cases hq : (s (1, 0)).1
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have ⟨_, hmin10, _⟩ := hgr10 (by omega)
          rw [hq] at hmin10
          have hlb10 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 0) : ℚ))
              (max ((if false = (s (2, 0)).1 then (4 : ℚ) else 6) * (s (2, 0)).2)
                   ((if false = (s (1, 1)).1 then (4 : ℚ) else 6) * (s (1, 1)).2)) ≤ 1 / 6 := by
            rw [hs20_f, hs11_f]
            apply max_le (by norm_num)
            apply max_le
            · norm_num; linarith only [hs20_le]
            · norm_num; linarith only [hs11_le]
          have hle16 : (s (1, 0)).2 ≤ 1 / 6 := hmin10 (1 / 6) hlb10
            ⟨-1, -1, by simp,
              by norm_num; linarith only [hxhi],
              by norm_num; linarith only [hxlo],
              by norm_num; linarith only [hyhalf'],
              by norm_num; linarith only [hylo]⟩
          linarith only [hle16]
        · simp only [↓reduceIte]; linarith only [hs10_le]
      · split_ifs <;> linarith only [hs01_le]
    exact hno true 1 hlb0 (le_refl 1)
      ⟨0, 0, by simp,
        by norm_num; linarith only [hxhi],
        by norm_num; linarith only [hxlo],
        by norm_num; linarith only [hyhalf'],
        by norm_num; linarith only [hylo]⟩
