import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1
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

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro e x y hxlo hxhi hylo hyhi ⟨s, hs, d0, p40, htg0, hno⟩
  have hxpos : 0 < x := by linarith only [hxlo]
  have hypos : 0 < y := by linarith only [hylo]
  -- (0, 0): d0 = 1 everywhere
  have ⟨_, hd0⟩ := tg_eval hxpos hypos htg0 0 0
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc0 : 2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1 := by
    norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hnoI0 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) :=
    no_zpow_band (by norm_num) hxpos 1 (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
  have hdrop0 : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := fun h => hnoI0 h.2.1
  rw [if_pos hc0, if_neg hdrop0] at hd0
  have hd0_eq : d0 = 1 := by omega
  subst hd0_eq
  -- (3, 0): d = -7 -> (s (3, 0)).1 = false everywhere
  obtain ⟨d30, _, htg30, _, hs30_le, hsc30, _⟩ := hs 3 0 (by omega) (by omega)
  have ⟨_, hd30⟩ := tg_eval hxpos hypos htg30 (-3) (-4)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc30 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 0)) := by
    norm_num; intro h1; linarith only [h1, hxlo]
  have hnoI30 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 0)) < (4 : ℚ) ^ i * x) :=
    no_zpow_band (by norm_num) hxpos (-2) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
  have hdrop30 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoI30 h.2.1
  rw [if_neg hc30, if_neg hdrop30] at hd30
  have hd30_eq : d30 = -7 := by omega
  subst hd30_eq; norm_num at hs30_le
  have hs30_f : (s (3, 0)).1 = false :=
    sc_true_impossible hxpos hypos hsc30 (-4) (-5) (by omega)
      (by norm_num; linarith only [hs30_le, hxlo]) (by norm_num; linarith only [hs30_le, hylo])
  -- (2, 0): (s (2, 0)).1 = false everywhere
  obtain ⟨d21, _, htg21, _, hs21_le, hsc21, hgr21⟩ := hs 2 1 (by omega) (by omega)
  norm_num at hs21_le
  obtain ⟨d20, p420, htg20, _, hs20_le, hsc20, hgr20⟩ := hs 2 0 (by omega) (by omega)
  norm_num at hs20_le
  have hs20_f : (s (2, 0)).1 = false := by
    have hnoI20 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) :=
      no_zpow_band (by norm_num) hxpos (-1) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    have hdrop20 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
        (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
        (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
      fun h => hnoI20 h.2.1
    have hc420 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0)) := by norm_num; linarith only [hxlo]
    by_cases hy925 : y ≤ 9 / 25
    · have ⟨_, hd20⟩ := tg_eval hxpos hypos htg20 (-2) (-2)
        (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
        (by norm_num; linarith only [hy925]) (by norm_num; linarith only [hylo])
      have hc20 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-2 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0)) :=
        fun h => hc420 h.1
      rw [if_neg hc20, if_neg hdrop20] at hd20
      have hd20_eq : d20 = -4 := by omega
      subst hd20_eq
      exact sc_true_impossible hxpos hypos hsc20 (-3) (-3) (by omega)
        (by norm_num; linarith only [hs20_le, hxlo]) (by norm_num; linarith only [hs20_le, hylo])
    · have hy925' : (9 / 25 : ℚ) < y := lt_of_not_ge hy925
      have ⟨hp420, hd20⟩ := tg_eval hxpos hypos htg20 (-2) (-3)
        (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
        (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hy925'])
      have hp420_eq : p420 = false := by rw [hp420]; exact decide_eq_false hc420
      have hc20 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0)) :=
        fun h => hc420 h.1
      rw [if_neg hc20, if_neg hdrop20] at hd20
      have hd20_eq : d20 = -5 := by omega
      subst hd20_eq; subst hp420_eq
      by_contra hne
      have ⟨_, _, hfail⟩ := hgr20 (by omega)
      have hlb20 : max (3 / 4 * (1 / (5 ^ 2 * 7 ^ 0) : ℚ))
          (max ((if false = (s (3, 0)).1 then (4 : ℚ) else 6) * (s (3, 0)).2)
               ((if false = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)) ≤ 1 / 25 := by
        rw [hs30_f]; apply max_le (by norm_num); apply max_le
        · norm_num; linarith only [hs30_le]
        · split_ifs <;> linarith only [hs21_le]
      exact hfail hne (1 / 25) hlb20 (by norm_num)
        ⟨-2, -3, by simp,
          by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
          by norm_num; linarith only [hyhi], by norm_num; linarith only [hy925']⟩
  -- (1, 1): d = -5, p4 = false -> show (s (1, 1)).1 = false ∨ (s (1, 1)).2 <= 1/36
  obtain ⟨_, _, _, _, hs12_le, _, _⟩ := hs 1 2 (by omega) (by omega)
  norm_num at hs12_le
  obtain ⟨d11, p411, htg11, _, hs11_le, hsc11, hgr11⟩ := hs 1 1 (by omega) (by omega)
  have ⟨hp411, hd11⟩ := tg_eval hxpos hypos htg11 (-2) (-3)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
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
  subst hd11_eq; subst hp411_eq; norm_num at hs11_le
  have h11_ok : (if false = (s (1, 1)).1 then (4 : ℚ) else 6) * (s (1, 1)).2 ≤ 1 / 6 := by
    by_cases hy2770 : (27 / 70 : ℚ) < y
    · have hf : (s (1, 1)).1 = false :=
        sc_true_impossible hxpos hypos hsc11 (-3) (-4) (by omega)
          (by norm_num; linarith only [hs11_le, hxlo]) (by norm_num; linarith only [hs11_le, hy2770])
      rw [hf]; norm_num; linarith only [hs11_le]
    · have hy2770' : y ≤ 27 / 70 := le_of_not_gt hy2770
      by_cases hx64 : x ≤ 64 / 175
      · -- (2, 1) has d = -7 -> (s (2, 1)).1 = false -> greedy at (1, 1) forces (s (1, 1)).1 = false
        have ⟨_, hd21⟩ := tg_eval hxpos hypos htg21 (-3) (-4)
          (by norm_num; linarith only [hx64]) (by norm_num; linarith only [hxlo])
          (by norm_num; linarith only [hy2770']) (by norm_num; linarith only [hylo])
        have hc21 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 1)) := by
          norm_num; intro h1; linarith only [h1, hxlo]
        have hnoI21 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
          no_zpow_band (by norm_num) hxpos (-2) (by norm_num; linarith only [hx64]) (by norm_num; linarith only [hxlo])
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
        have hf : (s (1, 1)).1 = false := by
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
              by norm_num; linarith only [hx64], by norm_num; linarith only [hxlo],
              by norm_num; linarith only [hy2770'], by norm_num; linarith only [hylo]⟩
        rw [hf]; norm_num; linarith only [hs11_le]
      · have hx64' : (64 / 175 : ℚ) < x := lt_of_not_ge hx64
        by_cases hy38 : y ≤ 3 / 8
        · -- If (s (2, 1)).1 = false then (s (1, 1)).1 = false; if true then (s (1, 1)).2 <= 1/36
          cases h21 : (s (2, 1)).1
          · have hf : (s (1, 1)).1 = false := by
              by_contra hne
              have ⟨_, _, hfail⟩ := hgr11 (by omega)
              have hlb11 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 1) : ℚ))
                  (max ((if false = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)
                       ((if false = (s (1, 2)).1 then (4 : ℚ) else 6) * (s (1, 2)).2)) ≤ 1 / 35 := by
                rw [h21]; apply max_le (by norm_num); apply max_le
                · norm_num; linarith only [hs21_le]
                · split_ifs <;> linarith only [hs12_le]
              exact hfail hne (1 / 35) hlb11 (by norm_num)
                ⟨-2, -3, by simp,
                  by norm_num; linarith only [hxhi], by norm_num; linarith only [hx64'],
                  by norm_num; linarith only [hy38], by norm_num; linarith only [hylo]⟩
            rw [hf]; norm_num; linarith only [hs11_le]
          · cases h11 : (s (1, 1)).1
            · simp only [↓reduceIte]; linarith only [hs11_le]
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have ⟨_, hmin11, _⟩ := hgr11 (by omega)
              rw [h11] at hmin11
              have hlb11 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 1) : ℚ))
                  (max ((if true = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)
                       ((if true = (s (1, 2)).1 then (4 : ℚ) else 6) * (s (1, 2)).2)) ≤ 1 / 36 := by
                rw [h21]; apply max_le (by norm_num); apply max_le
                · norm_num; linarith only [hs21_le]
                · split_ifs <;> linarith only [hs12_le]
              have hle36 : (s (1, 1)).2 ≤ 1 / 36 := hmin11 (1 / 36) hlb11
                ⟨-3, -3, by simp,
                  by norm_num; linarith only [hxhi], by norm_num; linarith only [hx64'],
                  by norm_num; linarith only [hy38], by norm_num; linarith only [hylo]⟩
              linarith only [hle36]
        · -- Tiny corner: 64/175 < x <= 20/49 and 3/8 < y <= 27/70
          have hy38' : (3 / 8 : ℚ) < y := lt_of_not_ge hy38
          -- (3, 1): d = -10 -> (s (3, 1)).1 = true
          obtain ⟨d31, _, htg31, _, hs31_le, hsc31, _⟩ := hs 3 1 (by omega) (by omega)
          have ⟨_, hd31⟩ := tg_eval hxpos hypos htg31 (-5) (-6)
            (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hx64'])
            (by norm_num; linarith only [hy2770']) (by norm_num; linarith only [hy38'])
          have hc31 : 2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 1) := by
            norm_num; constructor <;> linarith only [hxhi, hy2770']
          have hnoI31 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
            no_zpow_band (by norm_num) hxpos (-4) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hx64'])
          have hdrop31 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧
              (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
              (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
            fun h => hnoI31 h.2.1
          rw [if_pos hc31, if_neg hdrop31] at hd31
          have hd31_eq : d31 = -10 := by omega
          subst hd31_eq; norm_num at hs31_le
          have hs31_t : (s (3, 1)).1 = true :=
            sc_false_impossible hxpos hypos hsc31 (-5) (-6) (by omega)
              (by norm_num; linarith only [hs31_le, hx64']) (by norm_num; linarith only [hs31_le, hy38'])
          -- (2, 2): d = -11, p4 = true -> (if true = (s (2, 2)).1 then 4 else 6) * (s (2, 2)).2 <= 1/210
          obtain ⟨_, _, _, _, hs32_le, _, _⟩ := hs 3 2 (by omega) (by omega)
          obtain ⟨_, _, _, _, hs23_le, _, _⟩ := hs 2 3 (by omega) (by omega)
          norm_num at hs32_le hs23_le
          obtain ⟨d22, p422, htg22, _, hs22_le, _, hgr22⟩ := hs 2 2 (by omega) (by omega)
          have ⟨hp422, hd22⟩ := tg_eval hxpos hypos htg22 (-5) (-6)
            (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hx64'])
            (by norm_num; linarith only [hy2770']) (by norm_num; linarith only [hy38'])
          have hp422_eq : p422 = true := by
            rw [hp422]; exact decide_eq_true (by norm_num; linarith only [hxhi])
          have hc22 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 2)) := by
            norm_num; intro _; linarith only [hy38']
          have hnoJ22 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y) :=
            no_j_band hypos (-7) (by norm_num; linarith only [hy2770']) (by norm_num; linarith only [hy38'])
          have hdrop22 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
              (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 2)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 2)) < (4 : ℚ) ^ i * x) ∧
              (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y)) :=
            fun h => hnoJ22 h.2.2
          rw [if_neg hc22, if_neg hdrop22] at hd22
          have hd22_eq : d22 = -11 := by omega
          subst hd22_eq; subst hp422_eq; norm_num at hs22_le
          have h22_ok : (if true = (s (2, 2)).1 then (4 : ℚ) else 6) * (s (2, 2)).2 ≤ 1 / 210 := by
            cases h32 : (s (3, 2)).1
            · cases h22 : (s (2, 2)).1
              · simp only [Bool.true_eq_false, ↓reduceIte]
                have ⟨_, hmin22, _⟩ := hgr22 (by omega)
                rw [h22] at hmin22
                have hlb22 : max (3 / 4 * (1 / (5 ^ 2 * 7 ^ 2) : ℚ))
                    (max ((if false = (s (3, 2)).1 then (4 : ℚ) else 6) * (s (3, 2)).2)
                         ((if false = (s (2, 3)).1 then (4 : ℚ) else 6) * (s (2, 3)).2)) ≤ 1 / 1260 := by
                  rw [h32]; apply max_le (by norm_num); apply max_le
                  · norm_num; linarith only [hs32_le]
                  · split_ifs <;> linarith only [hs23_le]
                have hle1260 : (s (2, 2)).2 ≤ 1 / 1260 := hmin22 (1 / 1260) hlb22
                  ⟨-5, -6, by simp,
                    by norm_num; linarith only [hxhi], by norm_num; linarith only [hx64'],
                    by norm_num; linarith only [hy2770'], by norm_num; linarith only [hy38']⟩
                linarith only [hle1260]
              · simp only [↓reduceIte]; linarith only [hs22_le]
            · have hs22_t : (s (2, 2)).1 = true := by
                by_contra hne
                have ⟨_, _, hfail⟩ := hgr22 (by omega)
                have hlb22 : max (3 / 4 * (1 / (5 ^ 2 * 7 ^ 2) : ℚ))
                    (max ((if true = (s (3, 2)).1 then (4 : ℚ) else 6) * (s (3, 2)).2)
                         ((if true = (s (2, 3)).1 then (4 : ℚ) else 6) * (s (2, 3)).2)) ≤ 1 / 1225 := by
                  rw [h32]; apply max_le (by norm_num); apply max_le
                  · norm_num; linarith only [hs32_le]
                  · split_ifs <;> linarith only [hs23_le]
                exact hfail hne (1 / 1225) hlb22 (by norm_num)
                  ⟨-5, -7, by simp,
                    by norm_num; linarith only [hxhi], by norm_num; linarith only [hx64'],
                    by norm_num; linarith only [hy2770'], by norm_num; linarith only [hy38']⟩
              rw [hs22_t]; norm_num; linarith only [hs22_le]
          -- (2, 1): d = -8 -> (if false = (s (2, 1)).1 then 4 else 6) * (s (2, 1)).2 <= 1/35
          have ⟨_, hd21⟩ := tg_eval hxpos hypos htg21 (-4) (-4)
            (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hx64'])
            (by norm_num; linarith only [hy2770']) (by norm_num; linarith only [hy38'])
          have hc21 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 1)) := by
            norm_num; intro _; linarith only [hy38']
          have hnoJ21 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y) :=
            no_j_band hypos (-5) (by norm_num; linarith only [hy2770']) (by norm_num; linarith only [hy38'])
          have hdrop21 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
              (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
              (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
            fun h => hnoJ21 h.2.2
          rw [if_neg hc21, if_neg hdrop21] at hd21
          have hd21_eq : d21 = -8 := by omega
          subst hd21_eq
          have h21_ok : (if false = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2 ≤ 1 / 35 := by
            cases h21 : (s (2, 1)).1
            · simp only [↓reduceIte]; linarith only [hs21_le]
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have ⟨_, hmin21, _⟩ := hgr21 (by omega)
              rw [h21] at hmin21
              have hlb21 : max (3 / 4 * (1 / (5 ^ 2 * 7 ^ 1) : ℚ))
                  (max ((if true = (s (3, 1)).1 then (4 : ℚ) else 6) * (s (3, 1)).2)
                       ((if true = (s (2, 2)).1 then (4 : ℚ) else 6) * (s (2, 2)).2)) ≤ 1 / 210 := by
                rw [hs31_t]; apply max_le (by norm_num); apply max_le
                · norm_num; linarith only [hs31_le]
                · exact h22_ok
              have hle210 : (s (2, 1)).2 ≤ 1 / 210 := hmin21 (1 / 210) hlb21
                ⟨-4, -5, by simp,
                  by norm_num; linarith only [hxhi], by norm_num; linarith only [hx64'],
                  by norm_num; linarith only [hy2770'], by norm_num; linarith only [hy38']⟩
              linarith only [hle210]
          have hf : (s (1, 1)).1 = false := by
            by_contra hne
            have ⟨_, _, hfail⟩ := hgr11 (by omega)
            have hlb11 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 1) : ℚ))
                (max ((if false = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)
                     ((if false = (s (1, 2)).1 then (4 : ℚ) else 6) * (s (1, 2)).2)) ≤ 1 / 35 := by
              apply max_le (by norm_num); apply max_le
              · exact h21_ok
              · split_ifs <;> linarith only [hs12_le]
            exact hfail hne (1 / 35) hlb11 (by norm_num)
              ⟨-2, -3, by simp,
                by norm_num; linarith only [hxhi], by norm_num; linarith only [hx64'],
                by norm_num; linarith only [hy2770'], by norm_num; linarith only [hy38']⟩
          rw [hf]; norm_num; linarith only [hs11_le]
  -- (1, 0): d = -2 -> if (s (1, 0)).1 = false then (s (1, 0)).2 <= 1/6
  obtain ⟨d10, _, htg10, _, hs10_le, _, hgr10⟩ := hs 1 0 (by omega) (by omega)
  obtain ⟨_, _, _, _, hs01_le, _, _⟩ := hs 0 1 (by omega) (by omega)
  norm_num at hs10_le hs01_le
  have ⟨_, hd10⟩ := tg_eval hxpos hypos htg10 (-1) (-1)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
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
  subst hd10_eq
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
          rw [hs20_f]; apply max_le (by norm_num); apply max_le
          · norm_num; linarith only [hs20_le]
          · exact h11_ok
        have hle16 : (s (1, 0)).2 ≤ 1 / 6 := hmin10 (1 / 6) hlb10
          ⟨-1, -1, by simp,
            by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
            by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
        linarith only [hle16]
      · simp only [↓reduceIte]; linarith only [hs10_le]
    · split_ifs <;> linarith only [hs01_le]
  exact hno true 1 hlb0 (le_refl 1)
    ⟨0, 0, by simp,
      by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
      by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
