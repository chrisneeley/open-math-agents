import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

-- Step Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1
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
theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro e x y hxlo hxhi hylo hyhi ⟨s, hs, d0, p40, htg0, hno⟩
  have hxpos : 0 < x := by linarith only [hxlo]
  have hypos : 0 < y := by linarith only [hylo]
  have ⟨_, hd0⟩ := tg_eval hxpos hypos htg0 0 0
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc0 : ¬ (2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1) := by
    norm_num; intro h1; linarith only [h1, hxlo]
  have hnoJ0 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-1) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop0 : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := fun h => hnoJ0 h.2.2
  rw [if_neg hc0, if_neg hdrop0] at hd0
  have hd0_eq : d0 = 0 := by omega
  subst hd0_eq
  -- (4, 0): d = -10 -> (s (4, 0)).1 = true
  obtain ⟨d40, _, htg40, _, hs40_le, hsc40, _⟩ := hs 4 0 (by omega) (by omega)
  have ⟨_, hd40⟩ := tg_eval hxpos hypos htg40 (-5) (-6)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc40 : 2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 4 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 4 * 7 ^ 0) := by
    norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hnoI40 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 4 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 4 * 7 ^ 0)) < (4 : ℚ) ^ i * x) :=
    no_zpow_band (by norm_num) hxpos (-4) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
  have hdrop40 : ¬ ((if (4 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 4 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 4 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 4 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 4 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoI40 h.2.1
  rw [if_pos hc40, if_neg hdrop40] at hd40
  have hd40_eq : d40 = -10 := by omega
  subst hd40_eq; norm_num at hs40_le
  have hs40_t : (s (4, 0)).1 = true :=
    sc_false_impossible hxpos hypos hsc40 (-5) (-6) (by omega)
      (by norm_num; linarith only [hs40_le, hxlo]) (by norm_num; linarith only [hs40_le, hylo])
  -- (3, 1): d = -11 -> (s (3, 1)).1 = false
  obtain ⟨d31, _, htg31, _, hs31_le, hsc31, _⟩ := hs 3 1 (by omega) (by omega)
  have ⟨_, hd31⟩ := tg_eval hxpos hypos htg31 (-5) (-6)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc31 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 1)) := by
    norm_num; intro h1; linarith only [h1, hxlo]
  have hnoJ31 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-7) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop31 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoJ31 h.2.2
  rw [if_neg hc31, if_neg hdrop31] at hd31
  have hd31_eq : d31 = -11 := by omega
  subst hd31_eq; norm_num at hs31_le
  have hs31_f : (s (3, 1)).1 = false :=
    sc_true_impossible hxpos hypos hsc31 (-6) (-7) (by omega)
      (by norm_num; linarith only [hs31_le, hxlo]) (by norm_num; linarith only [hs31_le, hylo])
  -- (2, 2): d = -11 -> (s (2, 2)).1 = false
  obtain ⟨d22, _, htg22, _, hs22_le, hsc22, _⟩ := hs 2 2 (by omega) (by omega)
  have ⟨_, hd22⟩ := tg_eval hxpos hypos htg22 (-5) (-6)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc22 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 2)) := by
    norm_num; intro h1; linarith only [h1, hxlo]
  have hnoJ22 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-7) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop22 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 2)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 2)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoJ22 h.2.2
  rw [if_neg hc22, if_neg hdrop22] at hd22
  have hd22_eq : d22 = -11 := by omega
  subst hd22_eq; norm_num at hs22_le
  have hs22_f : (s (2, 2)).1 = false :=
    sc_true_impossible hxpos hypos hsc22 (-6) (-7) (by omega)
      (by norm_num; linarith only [hs22_le, hxlo]) (by norm_num; linarith only [hs22_le, hylo])
  -- (3, 0): d = -8, p4 = true -> (s (3, 0)).1 = true
  obtain ⟨d30, p430, htg30, _, hs30_le, _, hgr30⟩ := hs 3 0 (by omega) (by omega)
  have ⟨hp430, hd30⟩ := tg_eval hxpos hypos htg30 (-4) (-4)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hp430_eq : p430 = true := by rw [hp430]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  have hc30 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 0)) := by
    norm_num; intro _; linarith only [hylo]
  have hnoJ30 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-5) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop30 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoJ30 h.2.2
  rw [if_neg hc30, if_neg hdrop30] at hd30
  have hd30_eq : d30 = -8 := by omega
  subst hd30_eq; subst hp430_eq; norm_num at hs30_le
  have hs30_t : (s (3, 0)).1 = true := by
    by_contra hne
    have ⟨_, _, hfail⟩ := hgr30 (by omega)
    have hlb30 : max (3 / 4 * (1 / (5 ^ 3 * 7 ^ 0) : ℚ))
        (max ((if true = (s (4, 0)).1 then (4 : ℚ) else 6) * (s (4, 0)).2)
             ((if true = (s (3, 1)).1 then (4 : ℚ) else 6) * (s (3, 1)).2)) ≤ 1 / 125 := by
      rw [hs40_t]; apply max_le (by norm_num); apply max_le
      · norm_num; linarith only [hs40_le]
      · split_ifs <;> linarith only [hs31_le]
    exact hfail hne (1 / 125) hlb30 (by norm_num)
      ⟨-4, -5, by simp,
        by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
        by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  -- (2, 1): d = -9, p4 = false -> (s (2, 1)).1 = false and (s (2, 1)).2 <= 1/210
  obtain ⟨d21, p421, htg21, _, hs21_le, _, hgr21⟩ := hs 2 1 (by omega) (by omega)
  have ⟨hp421, hd21⟩ := tg_eval hxpos hypos htg21 (-4) (-5)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc421 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1)) := by norm_num; linarith only [hxlo]
  have hp421_eq : p421 = false := by rw [hp421]; exact decide_eq_false hc421
  have hc21 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-5 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 1)) :=
    fun h => hc421 h.1
  have hnoI21 : ¬ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) :=
    no_zpow_band (by norm_num) hxpos (-3) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
  have hdrop21 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoI21 h.2.1
  rw [if_neg hc21, if_neg hdrop21] at hd21
  have hd21_eq : d21 = -9 := by omega
  subst hd21_eq; subst hp421_eq; norm_num at hs21_le
  have hlb21_le : max (3 / 4 * (1 / (5 ^ 2 * 7 ^ 1) : ℚ))
      (max ((if false = (s (3, 1)).1 then (4 : ℚ) else 6) * (s (3, 1)).2)
           ((if false = (s (2, 2)).1 then (4 : ℚ) else 6) * (s (2, 2)).2)) ≤ 1 / 210 := by
    rw [hs31_f, hs22_f]; apply max_le (by norm_num); apply max_le
    · norm_num; linarith only [hs31_le]
    · norm_num; linarith only [hs22_le]
  have hs21_f : (s (2, 1)).1 = false := by
    by_contra hne
    have ⟨_, _, hfail⟩ := hgr21 (by omega)
    exact hfail hne (1 / 210) hlb21_le (by norm_num)
      ⟨-4, -5, by simp,
        by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
        by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have hs21_le210 : (s (2, 1)).2 ≤ 1 / 210 := by
    have ⟨_, hmin21, _⟩ := hgr21 (by omega)
    rw [hs21_f] at hmin21
    exact hmin21 (1 / 210) hlb21_le
      ⟨-4, -5, by simp,
        by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
        by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  -- (2, 0): d = -6, p4 = true -> (s (2, 0)).1 = true
  obtain ⟨d20, p420, htg20, _, hs20_le, _, hgr20⟩ := hs 2 0 (by omega) (by omega)
  have ⟨hp420, hd20⟩ := tg_eval hxpos hypos htg20 (-3) (-3)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hp420_eq : p420 = true := by rw [hp420]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  have hc20 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0)) := by
    norm_num; intro _; linarith only [hylo]
  have hnoJ20 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-4) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop20 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoJ20 h.2.2
  rw [if_neg hc20, if_neg hdrop20] at hd20
  have hd20_eq : d20 = -6 := by omega
  subst hd20_eq; subst hp420_eq; norm_num at hs20_le
  have hs20_t : (s (2, 0)).1 = true := by
    by_contra hne
    have ⟨_, _, hfail⟩ := hgr20 (by omega)
    have hlb20 : max (3 / 4 * (1 / (5 ^ 2 * 7 ^ 0) : ℚ))
        (max ((if true = (s (3, 0)).1 then (4 : ℚ) else 6) * (s (3, 0)).2)
             ((if true = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)) ≤ 1 / 25 := by
      rw [hs30_t]; apply max_le (by norm_num); apply max_le
      · norm_num; linarith only [hs30_le]
      · split_ifs <;> linarith only [hs21_le]
    exact hfail hne (1 / 25) hlb20 (by norm_num)
      ⟨-3, -4, by simp,
        by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
        by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  -- (1, 1): d = -6, p4 = true -> (s (1, 1)).1 = true
  obtain ⟨_, _, _, _, hs12_le, _, _⟩ := hs 1 2 (by omega) (by omega)
  norm_num at hs12_le
  obtain ⟨d11, p411, htg11, _, hs11_le, _, hgr11⟩ := hs 1 1 (by omega) (by omega)
  have ⟨hp411, hd11⟩ := tg_eval hxpos hypos htg11 (-3) (-3)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hp411_eq : p411 = true := by rw [hp411]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  have hc11 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 1)) := by
    norm_num; intro _; linarith only [hylo]
  have hnoJ11 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-4) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop11 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoJ11 h.2.2
  rw [if_neg hc11, if_neg hdrop11] at hd11
  have hd11_eq : d11 = -6 := by omega
  subst hd11_eq; subst hp411_eq; norm_num at hs11_le
  have hs11_t : (s (1, 1)).1 = true := by
    by_contra hne
    have ⟨_, _, hfail⟩ := hgr11 (by omega)
    have hlb11 : max (3 / 4 * (1 / (5 ^ 1 * 7 ^ 1) : ℚ))
        (max ((if true = (s (2, 1)).1 then (4 : ℚ) else 6) * (s (2, 1)).2)
             ((if true = (s (1, 2)).1 then (4 : ℚ) else 6) * (s (1, 2)).2)) ≤ 1 / 35 := by
      rw [hs21_f]; apply max_le (by norm_num); apply max_le
      · norm_num; linarith only [hs21_le210]
      · split_ifs <;> linarith only [hs12_le]
    exact hfail hne (1 / 35) hlb11 (by norm_num)
      ⟨-3, -4, by simp,
        by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
        by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  -- (1, 0): d = -3 -> if (s (1, 0)).1 = true then (s (1, 0)).2 <= 1/6
  obtain ⟨d10, _, htg10, _, hs10_le, _, hgr10⟩ := hs 1 0 (by omega) (by omega)
  obtain ⟨_, _, _, _, hs01_le, _, _⟩ := hs 0 1 (by omega) (by omega)
  norm_num at hs10_le hs01_le
  have ⟨_, hd10⟩ := tg_eval hxpos hypos htg10 (-2) (-1)
    (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo])
    (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc10 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-1 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 0)) := by
    norm_num; intro _; linarith only [hylo]
  have hnoJ10 : ¬ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y) :=
    no_j_band hypos (-2) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hdrop10 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧
      (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) :=
    fun h => hnoJ10 h.2.2
  rw [if_neg hc10, if_neg hdrop10] at hd10
  have hd10_eq : d10 = -3 := by omega
  subst hd10_eq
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
          rw [hs20_t, hs11_t]; apply max_le (by norm_num); apply max_le
          · norm_num; linarith only [hs20_le]
          · norm_num; linarith only [hs11_le]
        have hle16 : (s (1, 0)).2 ≤ 1 / 6 := hmin10 (1 / 6) hlb10
          ⟨-2, -2, by simp,
            by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
            by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
        linarith only [hle16]
    · split_ifs <;> linarith only [hs01_le]
  exact hno false 1 hlb0 (le_refl 1)
    ⟨0, 0, by simp,
      by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo],
      by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
