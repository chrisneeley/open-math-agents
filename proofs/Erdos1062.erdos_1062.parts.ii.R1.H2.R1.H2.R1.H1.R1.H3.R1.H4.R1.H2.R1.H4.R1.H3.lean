import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1

-- Step Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3
-- Credit: @chrisneeley

open scoped Classical

private def Sc (x y : ℚ) (q : Bool) (d : ℤ) (w : ℚ) : Prop :=
  ∃ u v : ℤ, u + v + (if q then 1 else 0) = d ∧
    4 ^ u * x ≤ (if q then w / 2 else w) ∧ (if q then w / 2 else w) < 4 ^ (u + 1) * x ∧
    3 ^ v * y ≤ (if q then w / 2 else w) ∧ (if q then w / 2 else w) < 3 ^ (v + 1) * y

private def Tg (x y : ℚ) (e : Bool) (v : ℚ) (d : ℤ) (p4 : Bool) : Prop :=
  ∃ a b : ℤ, 4 ^ a * x ≤ v ∧ v < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ v ∧ v < 3 ^ (b + 1) * y ∧
    p4 = decide (2 * 4 ^ a * x ≤ v) ∧
    d = a + b + (if 2 * 4 ^ a * x ≤ v ∧ 2 * 3 ^ b * y ≤ v then 1 else 0) -
      (if e = true ∧ (∃ i : ℤ, 4 ^ i * x ≤ 5 * v ∧ 4 * v < 4 ^ i * x) ∧
        (∃ j : ℤ, 2 * 3 ^ j * y ≤ v ∧ 5 * v < 12 * 3 ^ j * y) then 1 else 0)

private def Lb (v : ℚ) (q : Bool) (a b : Bool × ℚ) : ℚ :=
  max (3 / 4 * v) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))

private def Sol (e : Bool) (x y : ℚ) : Prop :=
  ∃ s : ℕ × ℕ → Bool × ℚ,
    (∀ i j, 1 ≤ i + j → i + j ≤ 5 →
      let v : ℚ := 1 / (5 ^ i * 7 ^ j); ∃ d p4, Tg x y (if i = 0 then e else true) v d p4 ∧
      3 / 4 * v ≤ (s (i, j)).2 ∧ (s (i, j)).2 ≤ v ∧ Sc x y (s (i, j)).1 d (s (i, j)).2 ∧
      (i + j < 5 → let a := s (i + 1, j); let b := s (i, j + 1); let r := s (i, j)
        Lb v r.1 a b ≤ r.2 ∧ (∀ w, Lb v r.1 a b ≤ w → Sc x y r.1 d w → r.2 ≤ w) ∧
        (r.1 ≠ p4 → ∀ w, Lb v p4 a b ≤ w → w ≤ v → ¬ Sc x y p4 d w))) ∧
    ∃ d p4, Tg x y e 1 d p4 ∧ ∀ q w, Lb 1 q (s (1, 0)) (s (0, 1)) ≤ w → w ≤ 1 → ¬ Sc x y q d w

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
    (hx : 0 < x) (hy : 0 < y) (htg : Tg x y e v d p4)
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

private lemma sc_imp_hi (q0 : Bool) {x y w W : ℚ} {q : Bool} {d : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hsc : Sc x y q d w) (hw : q = q0 → w ≤ W)
    (ku kv : ℤ) (hsum : ku + kv + (if q0 then 1 else 0) < d)
    (hu : (if q0 then W / 2 else W) < (4 : ℚ) ^ (ku + 1) * x)
    (hv : (if q0 then W / 2 else W) < (3 : ℚ) ^ (kv + 1) * y) : q = !q0 := by
  by_cases hq : q = q0
  · exfalso
    have hw' := hw hq
    subst hq
    obtain ⟨u, v, huv, hu1, _, hv1, _⟩ := hsc
    have htw : (if q then w / 2 else w) ≤ (if q then W / 2 else W) := by
      cases q <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith only [hw']
    have hu_le : u ≤ ku := by
      by_contra h
      have hge : (4 : ℚ) ^ (ku + 1) ≤ (4 : ℚ) ^ u := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hge, hu, hu1, htw, hx]
    have hv_le : v ≤ kv := by
      by_contra h
      have hge : (3 : ℚ) ^ (kv + 1) ≤ (3 : ℚ) ^ v := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hge, hv, hv1, htw, hy]
    omega
  · cases q <;> cases q0 <;> simp_all

private lemma sc_imp_lo (q0 : Bool) {x y w W : ℚ} {q : Bool} {d : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hsc : Sc x y q d w) (hw : q = q0 → W ≤ w)
    (ku kv : ℤ) (hsum : d < ku + kv + (if q0 then 1 else 0))
    (hu : (4 : ℚ) ^ ku * x ≤ (if q0 then W / 2 else W))
    (hv : (3 : ℚ) ^ kv * y ≤ (if q0 then W / 2 else W)) : q = !q0 := by
  by_cases hq : q = q0
  · exfalso
    have hw' := hw hq
    subst hq
    obtain ⟨u, v, huv, _, hu2, _, hv2⟩ := hsc
    have htw : (if q then W / 2 else W) ≤ (if q then w / 2 else w) := by
      cases q <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith only [hw']
    have hu_ge : ku ≤ u := by
      by_contra h
      have hle : (4 : ℚ) ^ (u + 1) ≤ (4 : ℚ) ^ ku := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hle, hu, hu2, htw, hx]
    have hv_ge : kv ≤ v := by
      by_contra h
      have hle : (3 : ℚ) ^ (v + 1) ≤ (3 : ℚ) ^ kv := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hle, hv, hv2, htw, hy]
    omega
  · cases q <;> cases q0 <;> simp_all

private lemma lb_le {v W : ℚ} {q : Bool} {a b : Bool × ℚ}
    (h0 : 3 / 4 * v ≤ W)
    (ha : (if q = a.1 then 4 else 6) * a.2 ≤ W)
    (hb : (if q = b.1 then 4 else 6) * b.2 ≤ W) : Lb v q a b ≤ W :=
  max_le h0 (max_le ha hb)

private lemma lb_a_le {v : ℚ} {q : Bool} {a b : Bool × ℚ} {r : ℚ}
    (h : Lb v q a b ≤ r) : (if q = a.1 then 4 else 6) * a.2 ≤ r :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h

private lemma lb_b_le {v : ℚ} {q : Bool} {a b : Bool × ℚ} {r : ℚ}
    (h : Lb v q a b ≤ r) : (if q = b.1 then 4 else 6) * b.2 ≤ r :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h

private lemma empty_int_elim (q0 : Bool) {r : Bool × ℚ} {lo hi : ℚ}
    (hlo : r.1 = q0 → lo ≤ r.2) (hhi : r.1 = q0 → r.2 ≤ hi) (hlt : hi < lo) : r.1 = !q0 := by
  by_cases hq : r.1 = q0
  · linarith only [hlo hq, hhi hq, hlt]
  · cases hr : r.1 <;> cases q0 <;> simp_all

private lemma child_ub_u {q : Bool} {c : Bool × ℚ} {wF wT W : ℚ}
    (hF : c.1 = false → c.2 ≤ wF) (hT : c.1 = true → c.2 ≤ wT)
    (h1 : (if q = false then 4 else 6) * wF ≤ W)
    (h2 : (if q = true then 4 else 6) * wT ≤ W) :
    (if q = c.1 then 4 else 6) * c.2 ≤ W := by
  cases hc : c.1
  · have := hF hc; cases q <;> simp at h1 ⊢ <;> linarith only [this, h1]
  · have := hT hc; cases q <;> simp at h2 ⊢ <;> linarith only [this, h2]

private lemma child_ub_k {q q0 : Bool} {c : Bool × ℚ} {w W : ℚ}
    (hq : c.1 = q0) (hw : c.1 = q0 → c.2 ≤ w)
    (h1 : (if q = q0 then 4 else 6) * w ≤ W) :
    (if q = c.1 then 4 else 6) * c.2 ≤ W := by
  rw [hq]
  have := hw hq
  cases q <;> cases q0 <;> simp at h1 ⊢ <;> linarith only [this, h1]


set_option maxHeartbeats 800000 in
private lemma refute_box_lo (e : Bool) (x y : ℚ)
    (hxlo : (4096 / 4375 : ℚ) < x) (hxhi : x ≤ (8192 / 8575 : ℚ))
    (hylo : (27 / 50 : ℚ) < y) (hyhi : y ≤ (3 / 5 : ℚ))
    (hsol : Sol e x y) : False := by
  obtain ⟨s, hs, d0, p40, htg0, hno⟩ := hsol
  have hxpos : 0 < x := by linarith only [hxlo]
  have hypos : 0 < y := by linarith only [hylo]
  obtain ⟨d_41, p4_41, htg_41, hlo_41, hhi_41, hsc_41, hgr_41⟩ := hs 4 1 (by omega) (by omega)
  have hlo_41' : (3 / 17500 : ℚ) ≤ (s (4, 1)).2 := by norm_num at hlo_41; linarith only [hlo_41]
  have hhi_41' : (s (4, 1)).2 ≤ (1 / 4375 : ℚ) := by norm_num at hhi_41; linarith only [hhi_41]
  have ⟨hp4_41, hd_41⟩ := tg_eval hxpos hypos htg_41 (-7 : ℤ) (-8 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_41 : 2 * (4 : ℚ) ^ (-7 : ℤ) * x ≤ 1 / (5 ^ 4 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-8 : ℤ) * y ≤ 1 / (5 ^ 4 * 7 ^ 1) := by norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hdrop_41 : ¬ ((if (4 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 4 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 4 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 4 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 4 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_j_band hypos (-8 : ℤ) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo]) h.2.2
  rw [if_pos hc_41, if_neg hdrop_41] at hd_41
  have hd_41_eq : d_41 = (-14 : ℤ) := by omega
  subst hd_41_eq
  have hp4_41_eq : p4_41 = true := by rw [hp4_41]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_41_eq
  have hq_41_3 : (s (4, 1)).1 = true := sc_imp_hi false hxpos hypos hsc_41 (fun _ => hhi_41') (-7 : ℤ) (-8 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_50, p4_50, htg_50, hlo_50, hhi_50, hsc_50, hgr_50⟩ := hs 5 0 (by omega) (by omega)
  have hlo_50' : (3 / 12500 : ℚ) ≤ (s (5, 0)).2 := by norm_num at hlo_50; linarith only [hlo_50]
  have hhi_50' : (s (5, 0)).2 ≤ (1 / 3125 : ℚ) := by norm_num at hhi_50; linarith only [hhi_50]
  have ⟨hp4_50, hd_50⟩ := tg_eval hxpos hypos htg_50 (-6 : ℤ) (-7 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_50 : ¬ (2 * (4 : ℚ) ^ (-6 : ℤ) * x ≤ 1 / (5 ^ 5 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-7 : ℤ) * y ≤ 1 / (5 ^ 5 * 7 ^ 0)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_50 : ¬ ((if (5 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 5 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 5 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 5 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 5 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_50, if_neg hdrop_50] at hd_50
  have hd_50_eq : d_50 = (-13 : ℤ) := by omega
  subst hd_50_eq
  have hp4_50_eq : p4_50 = false := by rw [hp4_50]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_50_eq
  have hq_50_6 : (s (5, 0)).1 = false := sc_imp_hi true hxpos hypos hsc_50 (fun _ => hhi_50') (-7 : ℤ) (-8 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_31, p4_31, htg_31, hlo_31, hhi_31, hsc_31, hgr_31⟩ := hs 3 1 (by omega) (by omega)
  have hlo_31' : (3 / 3500 : ℚ) ≤ (s (3, 1)).2 := by norm_num at hlo_31; linarith only [hlo_31]
  have hhi_31' : (s (3, 1)).2 ≤ (1 / 875 : ℚ) := by norm_num at hhi_31; linarith only [hhi_31]
  obtain ⟨hlb_31, hmin_31, hfail_31⟩ := hgr_31 (by omega)
  simp only [Nat.reduceAdd] at hlb_31 hmin_31 hfail_31
  have hlbmin_31_F_8 : (s (3, 1)).1 = false → (9 / 8750 : ℚ) ≤ (s (3, 1)).2 := fun hq => by have h1 := lb_a_le hlb_31; rw [hq, hq_41_3] at h1; simp at h1; linarith only [h1, (fun _ => hlo_41') hq_41_3]
  have ⟨hp4_31, hd_31⟩ := tg_eval hxpos hypos htg_31 (-5 : ℤ) (-6 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_31 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 1)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_31 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_31, if_neg hdrop_31] at hd_31
  have hd_31_eq : d_31 = (-11 : ℤ) := by omega
  subst hd_31_eq
  have hp4_31_eq : p4_31 = false := by rw [hp4_31]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_31_eq
  have hq_31_10 : (s (3, 1)).1 = false := sc_imp_hi true hxpos hypos hsc_31 (fun _ => hhi_31') (-6 : ℤ) (-7 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have htd_41_T_11 : (s (4, 1)).1 = true → (s (4, 1)).2 ≤ (1 / 5250 : ℚ) := fun hc => by have h1 := lb_a_le hlb_31; rw [hq_31_10, hc] at h1; simp at h1; linarith only [h1, (fun _ => hhi_31') hq_31_10]
  obtain ⟨d_40, p4_40, htg_40, hlo_40, hhi_40, hsc_40, hgr_40⟩ := hs 4 0 (by omega) (by omega)
  have hlo_40' : (3 / 2500 : ℚ) ≤ (s (4, 0)).2 := by norm_num at hlo_40; linarith only [hlo_40]
  have hhi_40' : (s (4, 0)).2 ≤ (1 / 625 : ℚ) := by norm_num at hhi_40; linarith only [hhi_40]
  obtain ⟨hlb_40, hmin_40, hfail_40⟩ := hgr_40 (by omega)
  simp only [Nat.reduceAdd] at hlb_40 hmin_40 hfail_40
  have ⟨hp4_40, hd_40⟩ := tg_eval hxpos hypos htg_40 (-5 : ℤ) (-6 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_40 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 4 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 4 * 7 ^ 0)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_40 : ¬ ((if (4 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 4 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 4 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 4 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 4 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_40, if_neg hdrop_40] at hd_40
  have hd_40_eq : d_40 = (-11 : ℤ) := by omega
  subst hd_40_eq
  have hp4_40_eq : p4_40 = false := by rw [hp4_40]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_40_eq
  have hq_40_14 : (s (4, 0)).1 = false := by by_contra hne; exact hfail_40 hne (4 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_50_6 (fun _ => hhi_50') (by norm_num)) (child_ub_k hq_41_3 htd_41_T_11 (by norm_num))) (by norm_num) ⟨(-5 : ℤ), (-6 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have hminw_40_F_15 : (s (4, 0)).1 = false → (s (4, 0)).2 ≤ (4 / 3125 : ℚ) := fun hq => by rw [hq] at hmin_40; exact hmin_40 (4 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_50_6 (fun _ => hhi_50') (by norm_num)) (child_ub_k hq_41_3 htd_41_T_11 (by norm_num))) ⟨(-5 : ℤ), (-6 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_12, p4_12, htg_12, hlo_12, hhi_12, hsc_12, hgr_12⟩ := hs 1 2 (by omega) (by omega)
  have hlo_12' : (3 / 980 : ℚ) ≤ (s (1, 2)).2 := by norm_num at hlo_12; linarith only [hlo_12]
  have hhi_12' : (s (1, 2)).2 ≤ (1 / 245 : ℚ) := by norm_num at hhi_12; linarith only [hhi_12]
  obtain ⟨hlb_12, hmin_12, hfail_12⟩ := hgr_12 (by omega)
  simp only [Nat.reduceAdd] at hlb_12 hmin_12 hfail_12
  have ⟨hp4_12, hd_12⟩ := tg_eval hxpos hypos htg_12 (-4 : ℤ) (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_12 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 2) ∧ 2 * (3 : ℚ) ^ (-5 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 2)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_12 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 2)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 2)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_12, if_neg hdrop_12] at hd_12
  have hd_12_eq : d_12 = (-9 : ℤ) := by omega
  subst hd_12_eq
  have hp4_12_eq : p4_12 = false := by rw [hp4_12]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_12_eq
  have hq_12_18 : (s (1, 2)).1 = false := sc_imp_hi true hxpos hypos hsc_12 (fun _ => hhi_12') (-5 : ℤ) (-6 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_22, p4_22, htg_22, hlo_22, hhi_22, hsc_22, hgr_22⟩ := hs 2 2 (by omega) (by omega)
  have hlo_22' : (3 / 4900 : ℚ) ≤ (s (2, 2)).2 := by norm_num at hlo_22; linarith only [hlo_22]
  have hhi_22' : (s (2, 2)).2 ≤ (1 / 1225 : ℚ) := by norm_num at hhi_22; linarith only [hhi_22]
  obtain ⟨hlb_22, hmin_22, hfail_22⟩ := hgr_22 (by omega)
  simp only [Nat.reduceAdd] at hlb_22 hmin_22 hfail_22
  have htd_22_T_20 : (s (2, 2)).1 = true → (s (2, 2)).2 ≤ (1 / 1470 : ℚ) := fun hc => by have h1 := lb_a_le hlb_12; rw [hq_12_18, hc] at h1; simp at h1; linarith only [h1, (fun _ => hhi_12') hq_12_18]
  obtain ⟨d_21, p4_21, htg_21, hlo_21, hhi_21, hsc_21, hgr_21⟩ := hs 2 1 (by omega) (by omega)
  have hlo_21' : (3 / 700 : ℚ) ≤ (s (2, 1)).2 := by norm_num at hlo_21; linarith only [hlo_21]
  have hhi_21' : (s (2, 1)).2 ≤ (1 / 175 : ℚ) := by norm_num at hhi_21; linarith only [hhi_21]
  obtain ⟨hlb_21, hmin_21, hfail_21⟩ := hgr_21 (by omega)
  simp only [Nat.reduceAdd] at hlb_21 hmin_21 hfail_21
  have hlbmin_21_T_22 : (s (2, 1)).1 = true → (27 / 4375 : ℚ) ≤ (s (2, 1)).2 := fun hq => by have h1 := lb_a_le hlb_21; rw [hq, hq_31_10] at h1; simp at h1; linarith only [h1, hlbmin_31_F_8 hq_31_10]
  have hq_21_23 : (s (2, 1)).1 = false := empty_int_elim true hlbmin_21_T_22 (fun _ => hhi_21') (by norm_num)
  have ⟨hp4_21, hd_21⟩ := tg_eval hxpos hypos htg_21 (-4 : ℤ) (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_21 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-5 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 1)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_21 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_21, if_neg hdrop_21] at hd_21
  have hd_21_eq : d_21 = (-9 : ℤ) := by omega
  subst hd_21_eq
  have hp4_21_eq : p4_21 = false := by rw [hp4_21]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_21_eq
  have hminw_21_F_25 : (s (2, 1)).1 = false → (s (2, 1)).2 ≤ (4 / 875 : ℚ) := fun hq => by rw [hq] at hmin_21; exact hmin_21 (4 / 875 : ℚ) (lb_le (by norm_num) (child_ub_k hq_31_10 (fun _ => hhi_31') (by norm_num)) (child_ub_u (fun _ => hhi_22') htd_22_T_20 (by norm_num) (by norm_num))) ⟨(-4 : ℤ), (-5 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_30, p4_30, htg_30, hlo_30, hhi_30, hsc_30, hgr_30⟩ := hs 3 0 (by omega) (by omega)
  have hlo_30' : (3 / 500 : ℚ) ≤ (s (3, 0)).2 := by norm_num at hlo_30; linarith only [hlo_30]
  have hhi_30' : (s (3, 0)).2 ≤ (1 / 125 : ℚ) := by norm_num at hhi_30; linarith only [hhi_30]
  obtain ⟨hlb_30, hmin_30, hfail_30⟩ := hgr_30 (by omega)
  simp only [Nat.reduceAdd] at hlb_30 hmin_30 hfail_30
  have hlbmin_30_T_27 : (s (3, 0)).1 = true → (9 / 1250 : ℚ) ≤ (s (3, 0)).2 := fun hq => by have h1 := lb_a_le hlb_30; rw [hq, hq_40_14] at h1; simp at h1; linarith only [h1, (fun _ => hlo_40') hq_40_14]
  have ⟨hp4_30, hd_30⟩ := tg_eval hxpos hypos htg_30 (-4 : ℤ) (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_30 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 0)) := by norm_num; intro _; linarith only [hylo]
  have hdrop_30 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_30, if_neg hdrop_30] at hd_30
  have hd_30_eq : d_30 = (-8 : ℤ) := by omega
  subst hd_30_eq
  have hp4_30_eq : p4_30 = true := by rw [hp4_30]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_30_eq
  have hq_30_29 : (s (3, 0)).1 = true := by by_contra hne; exact hfail_30 hne (24 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_40_14 hminw_40_F_15 (by norm_num)) (child_ub_k hq_31_10 (fun _ => hhi_31') (by norm_num))) (by norm_num) ⟨(-4 : ℤ), (-5 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have hminw_30_T_30 : (s (3, 0)).1 = true → (s (3, 0)).2 ≤ (24 / 3125 : ℚ) := fun hq => by rw [hq] at hmin_30; exact hmin_30 (24 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_40_14 hminw_40_F_15 (by norm_num)) (child_ub_k hq_31_10 (fun _ => hhi_31') (by norm_num))) ⟨(-4 : ℤ), (-5 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_02, p4_02, htg_02, hlo_02, hhi_02, hsc_02, hgr_02⟩ := hs 0 2 (by omega) (by omega)
  have hlo_02' : (3 / 196 : ℚ) ≤ (s (0, 2)).2 := by norm_num at hlo_02; linarith only [hlo_02]
  have hhi_02' : (s (0, 2)).2 ≤ (1 / 49 : ℚ) := by norm_num at hhi_02; linarith only [hhi_02]
  obtain ⟨hlb_02, hmin_02, hfail_02⟩ := hgr_02 (by omega)
  simp only [Nat.reduceAdd] at hlb_02 hmin_02 hfail_02
  obtain ⟨d_11, p4_11, htg_11, hlo_11, hhi_11, hsc_11, hgr_11⟩ := hs 1 1 (by omega) (by omega)
  have hlo_11' : (3 / 140 : ℚ) ≤ (s (1, 1)).2 := by norm_num at hlo_11; linarith only [hlo_11]
  have hhi_11' : (s (1, 1)).2 ≤ (1 / 35 : ℚ) := by norm_num at hhi_11; linarith only [hhi_11]
  obtain ⟨hlb_11, hmin_11, hfail_11⟩ := hgr_11 (by omega)
  simp only [Nat.reduceAdd] at hlb_11 hmin_11 hfail_11
  have ⟨hp4_11, hd_11⟩ := tg_eval hxpos hypos htg_11 (-3 : ℤ) (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_11 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 1)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_11 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_11, if_neg hdrop_11] at hd_11
  have hd_11_eq : d_11 = (-6 : ℤ) := by omega
  subst hd_11_eq
  have hp4_11_eq : p4_11 = false := by rw [hp4_11]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_11_eq
  have hq_11_34 : (s (1, 1)).1 = false := sc_imp_hi true hxpos hypos hsc_11 (fun _ => hhi_11') (-4 : ℤ) (-4 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have hminw_11_F_35 : (s (1, 1)).1 = false → (s (1, 1)).2 ≤ (1 / 45 : ℚ) := fun hq => by rw [hq] at hmin_11; exact hmin_11 (1 / 45 : ℚ) (lb_le (by norm_num) (child_ub_k hq_21_23 hminw_21_F_25 (by norm_num)) (child_ub_k hq_12_18 (fun _ => hhi_12') (by norm_num))) ⟨(-3 : ℤ), (-3 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_20, p4_20, htg_20, hlo_20, hhi_20, hsc_20, hgr_20⟩ := hs 2 0 (by omega) (by omega)
  have hlo_20' : (3 / 100 : ℚ) ≤ (s (2, 0)).2 := by norm_num at hlo_20; linarith only [hlo_20]
  have hhi_20' : (s (2, 0)).2 ≤ (1 / 25 : ℚ) := by norm_num at hhi_20; linarith only [hhi_20]
  obtain ⟨hlb_20, hmin_20, hfail_20⟩ := hgr_20 (by omega)
  simp only [Nat.reduceAdd] at hlb_20 hmin_20 hfail_20
  have hlbmin_20_F_37 : (s (2, 0)).1 = false → (27 / 625 : ℚ) ≤ (s (2, 0)).2 := fun hq => by have h1 := lb_a_le hlb_20; rw [hq, hq_30_29] at h1; simp at h1; linarith only [h1, hlbmin_30_T_27 hq_30_29]
  have hq_20_38 : (s (2, 0)).1 = true := empty_int_elim false hlbmin_20_F_37 (fun _ => hhi_20') (by norm_num)
  have ⟨hp4_20, hd_20⟩ := tg_eval hxpos hypos htg_20 (-3 : ℤ) (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_20 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0)) := by norm_num; intro _; linarith only [hylo]
  have hdrop_20 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_20, if_neg hdrop_20] at hd_20
  have hd_20_eq : d_20 = (-6 : ℤ) := by omega
  subst hd_20_eq
  have hp4_20_eq : p4_20 = true := by rw [hp4_20]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_20_eq
  have hminw_20_T_40 : (s (2, 0)).1 = true → (s (2, 0)).2 ≤ (96 / 3125 : ℚ) := fun hq => by rw [hq] at hmin_20; exact hmin_20 (96 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_30_29 hminw_30_T_30 (by norm_num)) (child_ub_k hq_21_23 hminw_21_F_25 (by norm_num))) ⟨(-3 : ℤ), (-4 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_01, p4_01, htg_01, hlo_01, hhi_01, hsc_01, hgr_01⟩ := hs 0 1 (by omega) (by omega)
  have hlo_01' : (3 / 28 : ℚ) ≤ (s (0, 1)).2 := by norm_num at hlo_01; linarith only [hlo_01]
  have hhi_01' : (s (0, 1)).2 ≤ (1 / 7 : ℚ) := by norm_num at hhi_01; linarith only [hhi_01]
  obtain ⟨hlb_01, hmin_01, hfail_01⟩ := hgr_01 (by omega)
  simp only [Nat.reduceAdd] at hlb_01 hmin_01 hfail_01
  have ⟨hp4_01, hd_01⟩ := tg_eval hxpos hypos htg_01 (-2 : ℤ) (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_01 : 2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 0 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-2 : ℤ) * y ≤ 1 / (5 ^ 0 * 7 ^ 1) := by norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hdrop_01 : ¬ ((if (0 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 0 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 0 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 0 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 0 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-1 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_pos hc_01, if_neg hdrop_01] at hd_01
  have hd_01_eq : d_01 = (-3 : ℤ) := by omega
  subst hd_01_eq
  have hp4_01_eq : p4_01 = true := by rw [hp4_01]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_01_eq
  have hq_01_43 : (s (0, 1)).1 = true := sc_imp_hi false hxpos hypos hsc_01 (fun _ => hhi_01') (-2 : ℤ) (-2 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have hminw_01_T_44 : (s (0, 1)).1 = true → (s (0, 1)).2 ≤ (2 / 15 : ℚ) := fun hq => by rw [hq] at hmin_01; exact hmin_01 (2 / 15 : ℚ) (lb_le (by norm_num) (child_ub_k hq_11_34 hminw_11_F_35 (by norm_num)) (child_ub_u (fun _ => hhi_02') (fun _ => hhi_02') (by norm_num) (by norm_num))) ⟨(-2 : ℤ), (-2 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_10, p4_10, htg_10, hlo_10, hhi_10, hsc_10, hgr_10⟩ := hs 1 0 (by omega) (by omega)
  have hlo_10' : (3 / 20 : ℚ) ≤ (s (1, 0)).2 := by norm_num at hlo_10; linarith only [hlo_10]
  have hhi_10' : (s (1, 0)).2 ≤ (1 / 5 : ℚ) := by norm_num at hhi_10; linarith only [hhi_10]
  obtain ⟨hlb_10, hmin_10, hfail_10⟩ := hgr_10 (by omega)
  simp only [Nat.reduceAdd] at hlb_10 hmin_10 hfail_10
  have ⟨hp4_10, hd_10⟩ := tg_eval hxpos hypos htg_10 (-2 : ℤ) (-1 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_10 : ¬ (2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-1 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 0)) := by norm_num; intro _; linarith only [hylo]
  have hdrop_10 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_j_band hypos (-2 : ℤ) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo]) h.2.2
  rw [if_neg hc_10, if_neg hdrop_10] at hd_10
  have hd_10_eq : d_10 = (-3 : ℤ) := by omega
  subst hd_10_eq
  have hp4_10_eq : p4_10 = true := by rw [hp4_10]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_10_eq
  have hq_10_47 : (s (1, 0)).1 = true := by by_contra hne; exact hfail_10 hne (3 / 20 : ℚ) (lb_le (by norm_num) (child_ub_k hq_20_38 hminw_20_T_40 (by norm_num)) (child_ub_k hq_11_34 hminw_11_F_35 (by norm_num))) (by norm_num) ⟨(-2 : ℤ), (-2 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have hminw_10_T_48 : (s (1, 0)).1 = true → (s (1, 0)).2 ≤ (3 / 20 : ℚ) := fun hq => by rw [hq] at hmin_10; exact hmin_10 (3 / 20 : ℚ) (lb_le (by norm_num) (child_ub_k hq_20_38 hminw_20_T_40 (by norm_num)) (child_ub_k hq_11_34 hminw_11_F_35 (by norm_num))) ⟨(-2 : ℤ), (-2 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have ⟨_, hd0⟩ := tg_eval hxpos hypos htg0 (0 : ℤ) (0 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc0 : ¬ (2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop0 : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (1 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc0, if_neg hdrop0] at hd0
  have hd0_eq : d0 = (0 : ℤ) := by omega
  subst hd0_eq
  exact hno false (8192 / 8575 : ℚ) (lb_le (by norm_num) (child_ub_k hq_10_47 hminw_10_T_48 (by norm_num)) (child_ub_k hq_01_43 hminw_01_T_44 (by norm_num))) (by norm_num) ⟨(0 : ℤ), (0 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩

set_option maxHeartbeats 800000 in
private lemma refute_box_hi (e : Bool) (x y : ℚ)
    (hxlo : (4096 / 4375 : ℚ) < x) (hxhi : x ≤ (8192 / 8575 : ℚ))
    (hylo : (3 / 5 : ℚ) < y) (hyhi : y ≤ (2187 / 3500 : ℚ))
    (hsol : Sol e x y) : False := by
  obtain ⟨s, hs, d0, p40, htg0, hno⟩ := hsol
  have hxpos : 0 < x := by linarith only [hxlo]
  have hypos : 0 < y := by linarith only [hylo]
  obtain ⟨d_41, p4_41, htg_41, hlo_41, hhi_41, hsc_41, hgr_41⟩ := hs 4 1 (by omega) (by omega)
  have hlo_41' : (3 / 17500 : ℚ) ≤ (s (4, 1)).2 := by norm_num at hlo_41; linarith only [hlo_41]
  have hhi_41' : (s (4, 1)).2 ≤ (1 / 4375 : ℚ) := by norm_num at hhi_41; linarith only [hhi_41]
  have ⟨hp4_41, hd_41⟩ := tg_eval hxpos hypos htg_41 (-7 : ℤ) (-8 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_41 : 2 * (4 : ℚ) ^ (-7 : ℤ) * x ≤ 1 / (5 ^ 4 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-8 : ℤ) * y ≤ 1 / (5 ^ 4 * 7 ^ 1) := by norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hdrop_41 : ¬ ((if (4 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 4 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 4 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 4 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 4 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_j_band hypos (-8 : ℤ) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo]) h.2.2
  rw [if_pos hc_41, if_neg hdrop_41] at hd_41
  have hd_41_eq : d_41 = (-14 : ℤ) := by omega
  subst hd_41_eq
  have hp4_41_eq : p4_41 = true := by rw [hp4_41]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_41_eq
  have hq_41_3 : (s (4, 1)).1 = true := sc_imp_hi false hxpos hypos hsc_41 (fun _ => hhi_41') (-7 : ℤ) (-8 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_50, p4_50, htg_50, hlo_50, hhi_50, hsc_50, hgr_50⟩ := hs 5 0 (by omega) (by omega)
  have hlo_50' : (3 / 12500 : ℚ) ≤ (s (5, 0)).2 := by norm_num at hlo_50; linarith only [hlo_50]
  have hhi_50' : (s (5, 0)).2 ≤ (1 / 3125 : ℚ) := by norm_num at hhi_50; linarith only [hhi_50]
  have ⟨hp4_50, hd_50⟩ := tg_eval hxpos hypos htg_50 (-6 : ℤ) (-7 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_50 : ¬ (2 * (4 : ℚ) ^ (-6 : ℤ) * x ≤ 1 / (5 ^ 5 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-7 : ℤ) * y ≤ 1 / (5 ^ 5 * 7 ^ 0)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_50 : ¬ ((if (5 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 5 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 5 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 5 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 5 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_50, if_neg hdrop_50] at hd_50
  have hd_50_eq : d_50 = (-13 : ℤ) := by omega
  subst hd_50_eq
  have hp4_50_eq : p4_50 = false := by rw [hp4_50]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_50_eq
  have hq_50_6 : (s (5, 0)).1 = false := sc_imp_hi true hxpos hypos hsc_50 (fun _ => hhi_50') (-7 : ℤ) (-8 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_04, p4_04, htg_04, hlo_04, hhi_04, hsc_04, hgr_04⟩ := hs 0 4 (by omega) (by omega)
  have hlo_04' : (3 / 9604 : ℚ) ≤ (s (0, 4)).2 := by norm_num at hlo_04; linarith only [hlo_04]
  have hhi_04' : (s (0, 4)).2 ≤ (1 / 2401 : ℚ) := by norm_num at hhi_04; linarith only [hhi_04]
  obtain ⟨hlb_04, hmin_04, hfail_04⟩ := hgr_04 (by omega)
  simp only [Nat.reduceAdd] at hlb_04 hmin_04 hfail_04
  have ⟨hp4_04, hd_04⟩ := tg_eval hxpos hypos htg_04 (-6 : ℤ) (-7 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_04 : ¬ (2 * (4 : ℚ) ^ (-6 : ℤ) * x ≤ 1 / (5 ^ 0 * 7 ^ 4) ∧ 2 * (3 : ℚ) ^ (-7 : ℤ) * y ≤ 1 / (5 ^ 0 * 7 ^ 4)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_04 : ¬ ((if (0 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 0 * 7 ^ 4)) ∧ 4 * (1 / (5 ^ 0 * 7 ^ 4)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 0 * 7 ^ 4) ∧ 5 * (1 / (5 ^ 0 * 7 ^ 4)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_04, if_neg hdrop_04] at hd_04
  have hd_04_eq : d_04 = (-13 : ℤ) := by omega
  subst hd_04_eq
  have hp4_04_eq : p4_04 = false := by rw [hp4_04]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_04_eq
  have hq_04_9 : (s (0, 4)).1 = false := sc_imp_hi true hxpos hypos hsc_04 (fun _ => hhi_04') (-7 : ℤ) (-8 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_13, p4_13, htg_13, hlo_13, hhi_13, hsc_13, hgr_13⟩ := hs 1 3 (by omega) (by omega)
  have hlo_13' : (3 / 6860 : ℚ) ≤ (s (1, 3)).2 := by norm_num at hlo_13; linarith only [hlo_13]
  have hhi_13' : (s (1, 3)).2 ≤ (1 / 1715 : ℚ) := by norm_num at hhi_13; linarith only [hhi_13]
  obtain ⟨hlb_13, hmin_13, hfail_13⟩ := hgr_13 (by omega)
  simp only [Nat.reduceAdd] at hlb_13 hmin_13 hfail_13
  have ⟨hp4_13, hd_13⟩ := tg_eval hxpos hypos htg_13 (-6 : ℤ) (-7 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_13 : 2 * (4 : ℚ) ^ (-6 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 3) ∧ 2 * (3 : ℚ) ^ (-7 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 3) := by norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hdrop_13 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 3)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 3)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 3) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 3)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_pos hc_13, if_neg hdrop_13] at hd_13
  have hd_13_eq : d_13 = (-12 : ℤ) := by omega
  subst hd_13_eq
  have hp4_13_eq : p4_13 = true := by rw [hp4_13]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_13_eq
  have hq_13_12 : (s (1, 3)).1 = true := sc_imp_hi false hxpos hypos hsc_13 (fun _ => hhi_13') (-6 : ℤ) (-7 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_22, p4_22, htg_22, hlo_22, hhi_22, hsc_22, hgr_22⟩ := hs 2 2 (by omega) (by omega)
  have hlo_22' : (3 / 4900 : ℚ) ≤ (s (2, 2)).2 := by norm_num at hlo_22; linarith only [hlo_22]
  have hhi_22' : (s (2, 2)).2 ≤ (1 / 1225 : ℚ) := by norm_num at hhi_22; linarith only [hhi_22]
  obtain ⟨hlb_22, hmin_22, hfail_22⟩ := hgr_22 (by omega)
  simp only [Nat.reduceAdd] at hlb_22 hmin_22 hfail_22
  have ⟨hp4_22, hd_22⟩ := tg_eval hxpos hypos htg_22 (-6 : ℤ) (-7 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_22 : 2 * (4 : ℚ) ^ (-6 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 2 * (3 : ℚ) ^ (-7 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 2) := by norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hdrop_22 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 2)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 2)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_j_band hypos (-7 : ℤ) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo]) h.2.2
  rw [if_pos hc_22, if_neg hdrop_22] at hd_22
  have hd_22_eq : d_22 = (-12 : ℤ) := by omega
  subst hd_22_eq
  have hp4_22_eq : p4_22 = true := by rw [hp4_22]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_22_eq
  have hq_22_15 : (s (2, 2)).1 = true := sc_imp_hi false hxpos hypos hsc_22 (fun _ => hhi_22') (-6 : ℤ) (-7 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  obtain ⟨d_31, p4_31, htg_31, hlo_31, hhi_31, hsc_31, hgr_31⟩ := hs 3 1 (by omega) (by omega)
  have hlo_31' : (3 / 3500 : ℚ) ≤ (s (3, 1)).2 := by norm_num at hlo_31; linarith only [hlo_31]
  have hhi_31' : (s (3, 1)).2 ≤ (1 / 875 : ℚ) := by norm_num at hhi_31; linarith only [hhi_31]
  obtain ⟨hlb_31, hmin_31, hfail_31⟩ := hgr_31 (by omega)
  simp only [Nat.reduceAdd] at hlb_31 hmin_31 hfail_31
  have hlbmin_31_F_17 : (s (3, 1)).1 = false → (9 / 8750 : ℚ) ≤ (s (3, 1)).2 := fun hq => by have h1 := lb_a_le hlb_31; rw [hq, hq_41_3] at h1; simp at h1; linarith only [h1, (fun _ => hlo_41') hq_41_3]
  have ⟨hp4_31, hd_31⟩ := tg_eval hxpos hypos htg_31 (-5 : ℤ) (-6 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_31 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 1)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_31 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_31, if_neg hdrop_31] at hd_31
  have hd_31_eq : d_31 = (-11 : ℤ) := by omega
  subst hd_31_eq
  have hp4_31_eq : p4_31 = false := by rw [hp4_31]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_31_eq
  have hq_31_19 : (s (3, 1)).1 = false := sc_imp_hi true hxpos hypos hsc_31 (fun _ => hhi_31') (-6 : ℤ) (-7 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have htd_41_T_20 : (s (4, 1)).1 = true → (s (4, 1)).2 ≤ (1 / 5250 : ℚ) := fun hc => by have h1 := lb_a_le hlb_31; rw [hq_31_19, hc] at h1; simp at h1; linarith only [h1, (fun _ => hhi_31') hq_31_19]
  obtain ⟨d_40, p4_40, htg_40, hlo_40, hhi_40, hsc_40, hgr_40⟩ := hs 4 0 (by omega) (by omega)
  have hlo_40' : (3 / 2500 : ℚ) ≤ (s (4, 0)).2 := by norm_num at hlo_40; linarith only [hlo_40]
  have hhi_40' : (s (4, 0)).2 ≤ (1 / 625 : ℚ) := by norm_num at hhi_40; linarith only [hhi_40]
  obtain ⟨hlb_40, hmin_40, hfail_40⟩ := hgr_40 (by omega)
  simp only [Nat.reduceAdd] at hlb_40 hmin_40 hfail_40
  have ⟨hp4_40, hd_40⟩ := tg_eval hxpos hypos htg_40 (-5 : ℤ) (-6 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_40 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 4 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-6 : ℤ) * y ≤ 1 / (5 ^ 4 * 7 ^ 0)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_40 : ¬ ((if (4 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 4 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 4 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 4 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 4 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_40, if_neg hdrop_40] at hd_40
  have hd_40_eq : d_40 = (-11 : ℤ) := by omega
  subst hd_40_eq
  have hp4_40_eq : p4_40 = false := by rw [hp4_40]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_40_eq
  have hq_40_23 : (s (4, 0)).1 = false := sc_imp_hi true hxpos hypos hsc_40 (fun _ => hhi_40') (-6 : ℤ) (-7 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have hminw_40_F_24 : (s (4, 0)).1 = false → (s (4, 0)).2 ≤ (4 / 3125 : ℚ) := fun hq => by rw [hq] at hmin_40; exact hmin_40 (4 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_50_6 (fun _ => hhi_50') (by norm_num)) (child_ub_k hq_41_3 htd_41_T_20 (by norm_num))) ⟨(-5 : ℤ), (-6 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_03, p4_03, htg_03, hlo_03, hhi_03, hsc_03, hgr_03⟩ := hs 0 3 (by omega) (by omega)
  have hlo_03' : (3 / 1372 : ℚ) ≤ (s (0, 3)).2 := by norm_num at hlo_03; linarith only [hlo_03]
  have hhi_03' : (s (0, 3)).2 ≤ (1 / 343 : ℚ) := by norm_num at hhi_03; linarith only [hhi_03]
  obtain ⟨hlb_03, hmin_03, hfail_03⟩ := hgr_03 (by omega)
  simp only [Nat.reduceAdd] at hlb_03 hmin_03 hfail_03
  have ⟨hp4_03, hd_03⟩ := tg_eval hxpos hypos htg_03 (-5 : ℤ) (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_03 : ¬ (2 * (4 : ℚ) ^ (-5 : ℤ) * x ≤ 1 / (5 ^ 0 * 7 ^ 3) ∧ 2 * (3 : ℚ) ^ (-5 : ℤ) * y ≤ 1 / (5 ^ 0 * 7 ^ 3)) := by norm_num; intro _; linarith only [hylo]
  have hdrop_03 : ¬ ((if (0 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 0 * 7 ^ 3)) ∧ 4 * (1 / (5 ^ 0 * 7 ^ 3)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 0 * 7 ^ 3) ∧ 5 * (1 / (5 ^ 0 * 7 ^ 3)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_03, if_neg hdrop_03] at hd_03
  have hd_03_eq : d_03 = (-10 : ℤ) := by omega
  subst hd_03_eq
  have hp4_03_eq : p4_03 = true := by rw [hp4_03]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_03_eq
  have hq_03_27 : (s (0, 3)).1 = true := by by_contra hne; exact hfail_03 hne (6 / 2401 : ℚ) (lb_le (by norm_num) (child_ub_k hq_13_12 (fun _ => hhi_13') (by norm_num)) (child_ub_k hq_04_9 (fun _ => hhi_04') (by norm_num))) (by norm_num) ⟨(-5 : ℤ), (-6 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have hminw_03_T_28 : (s (0, 3)).1 = true → (s (0, 3)).2 ≤ (6 / 2401 : ℚ) := fun hq => by rw [hq] at hmin_03; exact hmin_03 (6 / 2401 : ℚ) (lb_le (by norm_num) (child_ub_k hq_13_12 (fun _ => hhi_13') (by norm_num)) (child_ub_k hq_04_9 (fun _ => hhi_04') (by norm_num))) ⟨(-5 : ℤ), (-6 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_12, p4_12, htg_12, hlo_12, hhi_12, hsc_12, hgr_12⟩ := hs 1 2 (by omega) (by omega)
  have hlo_12' : (3 / 980 : ℚ) ≤ (s (1, 2)).2 := by norm_num at hlo_12; linarith only [hlo_12]
  have hhi_12' : (s (1, 2)).2 ≤ (1 / 245 : ℚ) := by norm_num at hhi_12; linarith only [hhi_12]
  obtain ⟨hlb_12, hmin_12, hfail_12⟩ := hgr_12 (by omega)
  simp only [Nat.reduceAdd] at hlb_12 hmin_12 hfail_12
  have hlbmin_12_F_30 : (s (1, 2)).1 = false → (9 / 2450 : ℚ) ≤ (s (1, 2)).2 := fun hq => by have h1 := lb_a_le hlb_12; rw [hq, hq_22_15] at h1; simp at h1; linarith only [h1, (fun _ => hlo_22') hq_22_15]
  have ⟨hp4_12, hd_12⟩ := tg_eval hxpos hypos htg_12 (-4 : ℤ) (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_12 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 2) ∧ 2 * (3 : ℚ) ^ (-5 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 2)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_12 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 2)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 2)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_12, if_neg hdrop_12] at hd_12
  have hd_12_eq : d_12 = (-9 : ℤ) := by omega
  subst hd_12_eq
  have hp4_12_eq : p4_12 = false := by rw [hp4_12]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_12_eq
  have hq_12_32 : (s (1, 2)).1 = false := sc_imp_hi true hxpos hypos hsc_12 (fun _ => hhi_12') (-5 : ℤ) (-6 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have htd_22_T_33 : (s (2, 2)).1 = true → (s (2, 2)).2 ≤ (1 / 1470 : ℚ) := fun hc => by have h1 := lb_a_le hlb_12; rw [hq_12_32, hc] at h1; simp at h1; linarith only [h1, (fun _ => hhi_12') hq_12_32]
  obtain ⟨d_21, p4_21, htg_21, hlo_21, hhi_21, hsc_21, hgr_21⟩ := hs 2 1 (by omega) (by omega)
  have hlo_21' : (3 / 700 : ℚ) ≤ (s (2, 1)).2 := by norm_num at hlo_21; linarith only [hlo_21]
  have hhi_21' : (s (2, 1)).2 ≤ (1 / 175 : ℚ) := by norm_num at hhi_21; linarith only [hhi_21]
  obtain ⟨hlb_21, hmin_21, hfail_21⟩ := hgr_21 (by omega)
  simp only [Nat.reduceAdd] at hlb_21 hmin_21 hfail_21
  have hlbmin_21_T_35 : (s (2, 1)).1 = true → (27 / 4375 : ℚ) ≤ (s (2, 1)).2 := fun hq => by have h1 := lb_a_le hlb_21; rw [hq, hq_31_19] at h1; simp at h1; linarith only [h1, hlbmin_31_F_17 hq_31_19]
  have hq_21_36 : (s (2, 1)).1 = false := empty_int_elim true hlbmin_21_T_35 (fun _ => hhi_21') (by norm_num)
  have ⟨hp4_21, hd_21⟩ := tg_eval hxpos hypos htg_21 (-4 : ℤ) (-5 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_21 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-5 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 1)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_21 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_21, if_neg hdrop_21] at hd_21
  have hd_21_eq : d_21 = (-9 : ℤ) := by omega
  subst hd_21_eq
  have hp4_21_eq : p4_21 = false := by rw [hp4_21]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_21_eq
  have hminw_21_F_38 : (s (2, 1)).1 = false → (s (2, 1)).2 ≤ (4 / 875 : ℚ) := fun hq => by rw [hq] at hmin_21; exact hmin_21 (4 / 875 : ℚ) (lb_le (by norm_num) (child_ub_k hq_31_19 (fun _ => hhi_31') (by norm_num)) (child_ub_k hq_22_15 htd_22_T_33 (by norm_num))) ⟨(-4 : ℤ), (-5 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_30, p4_30, htg_30, hlo_30, hhi_30, hsc_30, hgr_30⟩ := hs 3 0 (by omega) (by omega)
  have hlo_30' : (3 / 500 : ℚ) ≤ (s (3, 0)).2 := by norm_num at hlo_30; linarith only [hlo_30]
  have hhi_30' : (s (3, 0)).2 ≤ (1 / 125 : ℚ) := by norm_num at hhi_30; linarith only [hhi_30]
  obtain ⟨hlb_30, hmin_30, hfail_30⟩ := hgr_30 (by omega)
  simp only [Nat.reduceAdd] at hlb_30 hmin_30 hfail_30
  have hlbmin_30_T_40 : (s (3, 0)).1 = true → (9 / 1250 : ℚ) ≤ (s (3, 0)).2 := fun hq => by have h1 := lb_a_le hlb_30; rw [hq, hq_40_23] at h1; simp at h1; linarith only [h1, (fun _ => hlo_40') hq_40_23]
  have ⟨hp4_30, hd_30⟩ := tg_eval hxpos hypos htg_30 (-4 : ℤ) (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_30 : ¬ (2 * (4 : ℚ) ^ (-4 : ℤ) * x ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 3 * 7 ^ 0)) := by norm_num; intro _; linarith only [hylo]
  have hdrop_30 : ¬ ((if (3 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 3 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 3 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 3 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 3 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_30, if_neg hdrop_30] at hd_30
  have hd_30_eq : d_30 = (-8 : ℤ) := by omega
  subst hd_30_eq
  have hp4_30_eq : p4_30 = true := by rw [hp4_30]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_30_eq
  have hq_30_42 : (s (3, 0)).1 = true := by by_contra hne; exact hfail_30 hne (24 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_40_23 hminw_40_F_24 (by norm_num)) (child_ub_k hq_31_19 (fun _ => hhi_31') (by norm_num))) (by norm_num) ⟨(-4 : ℤ), (-5 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have hminw_30_T_43 : (s (3, 0)).1 = true → (s (3, 0)).2 ≤ (24 / 3125 : ℚ) := fun hq => by rw [hq] at hmin_30; exact hmin_30 (24 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_40_23 hminw_40_F_24 (by norm_num)) (child_ub_k hq_31_19 (fun _ => hhi_31') (by norm_num))) ⟨(-4 : ℤ), (-5 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_02, p4_02, htg_02, hlo_02, hhi_02, hsc_02, hgr_02⟩ := hs 0 2 (by omega) (by omega)
  have hlo_02' : (3 / 196 : ℚ) ≤ (s (0, 2)).2 := by norm_num at hlo_02; linarith only [hlo_02]
  have hhi_02' : (s (0, 2)).2 ≤ (1 / 49 : ℚ) := by norm_num at hhi_02; linarith only [hhi_02]
  obtain ⟨hlb_02, hmin_02, hfail_02⟩ := hgr_02 (by omega)
  simp only [Nat.reduceAdd] at hlb_02 hmin_02 hfail_02
  have hlbmin_02_T_45 : (s (0, 2)).1 = true → (27 / 1225 : ℚ) ≤ (s (0, 2)).2 := fun hq => by have h1 := lb_a_le hlb_02; rw [hq, hq_12_32] at h1; simp at h1; linarith only [h1, hlbmin_12_F_30 hq_12_32]
  have hq_02_46 : (s (0, 2)).1 = false := empty_int_elim true hlbmin_02_T_45 (fun _ => hhi_02') (by norm_num)
  have ⟨hp4_02, hd_02⟩ := tg_eval hxpos hypos htg_02 (-3 : ℤ) (-4 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_02 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 0 * 7 ^ 2) ∧ 2 * (3 : ℚ) ^ (-4 : ℤ) * y ≤ 1 / (5 ^ 0 * 7 ^ 2)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_02 : ¬ ((if (0 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 0 * 7 ^ 2)) ∧ 4 * (1 / (5 ^ 0 * 7 ^ 2)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 0 * 7 ^ 2) ∧ 5 * (1 / (5 ^ 0 * 7 ^ 2)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_02, if_neg hdrop_02] at hd_02
  have hd_02_eq : d_02 = (-7 : ℤ) := by omega
  subst hd_02_eq
  have hp4_02_eq : p4_02 = false := by rw [hp4_02]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_02_eq
  have hminw_02_F_48 : (s (0, 2)).1 = false → (s (0, 2)).2 ≤ (4 / 245 : ℚ) := fun hq => by rw [hq] at hmin_02; exact hmin_02 (4 / 245 : ℚ) (lb_le (by norm_num) (child_ub_k hq_12_32 (fun _ => hhi_12') (by norm_num)) (child_ub_k hq_03_27 hminw_03_T_28 (by norm_num))) ⟨(-3 : ℤ), (-4 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_11, p4_11, htg_11, hlo_11, hhi_11, hsc_11, hgr_11⟩ := hs 1 1 (by omega) (by omega)
  have hlo_11' : (3 / 140 : ℚ) ≤ (s (1, 1)).2 := by norm_num at hlo_11; linarith only [hlo_11]
  have hhi_11' : (s (1, 1)).2 ≤ (1 / 35 : ℚ) := by norm_num at hhi_11; linarith only [hhi_11]
  obtain ⟨hlb_11, hmin_11, hfail_11⟩ := hgr_11 (by omega)
  simp only [Nat.reduceAdd] at hlb_11 hmin_11 hfail_11
  have ⟨hp4_11, hd_11⟩ := tg_eval hxpos hypos htg_11 (-3 : ℤ) (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_11 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 1)) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop_11 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_11, if_neg hdrop_11] at hd_11
  have hd_11_eq : d_11 = (-6 : ℤ) := by omega
  subst hd_11_eq
  have hp4_11_eq : p4_11 = false := by rw [hp4_11]; exact decide_eq_false (by norm_num; linarith only [hxlo])
  subst hp4_11_eq
  have hq_11_51 : (s (1, 1)).1 = false := sc_imp_hi true hxpos hypos hsc_11 (fun _ => hhi_11') (-4 : ℤ) (-4 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have hminw_11_F_52 : (s (1, 1)).1 = false → (s (1, 1)).2 ≤ (81 / 3500 : ℚ) := fun hq => by rw [hq] at hmin_11; exact hmin_11 (81 / 3500 : ℚ) (lb_le (by norm_num) (child_ub_k hq_21_36 hminw_21_F_38 (by norm_num)) (child_ub_k hq_12_32 (fun _ => hhi_12') (by norm_num))) ⟨(-3 : ℤ), (-3 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_20, p4_20, htg_20, hlo_20, hhi_20, hsc_20, hgr_20⟩ := hs 2 0 (by omega) (by omega)
  have hlo_20' : (3 / 100 : ℚ) ≤ (s (2, 0)).2 := by norm_num at hlo_20; linarith only [hlo_20]
  have hhi_20' : (s (2, 0)).2 ≤ (1 / 25 : ℚ) := by norm_num at hhi_20; linarith only [hhi_20]
  obtain ⟨hlb_20, hmin_20, hfail_20⟩ := hgr_20 (by omega)
  simp only [Nat.reduceAdd] at hlb_20 hmin_20 hfail_20
  have hlbmin_20_F_54 : (s (2, 0)).1 = false → (27 / 625 : ℚ) ≤ (s (2, 0)).2 := fun hq => by have h1 := lb_a_le hlb_20; rw [hq, hq_30_42] at h1; simp at h1; linarith only [h1, hlbmin_30_T_40 hq_30_42]
  have hq_20_55 : (s (2, 0)).1 = true := empty_int_elim false hlbmin_20_F_54 (fun _ => hhi_20') (by norm_num)
  have ⟨hp4_20, hd_20⟩ := tg_eval hxpos hypos htg_20 (-3 : ℤ) (-3 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_20 : ¬ (2 * (4 : ℚ) ^ (-3 : ℤ) * x ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-3 : ℤ) * y ≤ 1 / (5 ^ 2 * 7 ^ 0)) := by norm_num; intro _; linarith only [hylo]
  have hdrop_20 : ¬ ((if (2 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 2 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 2 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 2 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 2 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc_20, if_neg hdrop_20] at hd_20
  have hd_20_eq : d_20 = (-6 : ℤ) := by omega
  subst hd_20_eq
  have hp4_20_eq : p4_20 = true := by rw [hp4_20]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_20_eq
  have hminw_20_T_57 : (s (2, 0)).1 = true → (s (2, 0)).2 ≤ (96 / 3125 : ℚ) := fun hq => by rw [hq] at hmin_20; exact hmin_20 (96 / 3125 : ℚ) (lb_le (by norm_num) (child_ub_k hq_30_42 hminw_30_T_43 (by norm_num)) (child_ub_k hq_21_36 hminw_21_F_38 (by norm_num))) ⟨(-3 : ℤ), (-4 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_01, p4_01, htg_01, hlo_01, hhi_01, hsc_01, hgr_01⟩ := hs 0 1 (by omega) (by omega)
  have hlo_01' : (3 / 28 : ℚ) ≤ (s (0, 1)).2 := by norm_num at hlo_01; linarith only [hlo_01]
  have hhi_01' : (s (0, 1)).2 ≤ (1 / 7 : ℚ) := by norm_num at hhi_01; linarith only [hhi_01]
  obtain ⟨hlb_01, hmin_01, hfail_01⟩ := hgr_01 (by omega)
  simp only [Nat.reduceAdd] at hlb_01 hmin_01 hfail_01
  have ⟨hp4_01, hd_01⟩ := tg_eval hxpos hypos htg_01 (-2 : ℤ) (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_01 : 2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 0 * 7 ^ 1) ∧ 2 * (3 : ℚ) ^ (-2 : ℤ) * y ≤ 1 / (5 ^ 0 * 7 ^ 1) := by norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hdrop_01 : ¬ ((if (0 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 0 * 7 ^ 1)) ∧ 4 * (1 / (5 ^ 0 * 7 ^ 1)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 0 * 7 ^ 1) ∧ 5 * (1 / (5 ^ 0 * 7 ^ 1)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (-1 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_pos hc_01, if_neg hdrop_01] at hd_01
  have hd_01_eq : d_01 = (-3 : ℤ) := by omega
  subst hd_01_eq
  have hp4_01_eq : p4_01 = true := by rw [hp4_01]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_01_eq
  have hq_01_60 : (s (0, 1)).1 = true := sc_imp_hi false hxpos hypos hsc_01 (fun _ => hhi_01') (-2 : ℤ) (-2 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have hminw_01_T_61 : (s (0, 1)).1 = true → (s (0, 1)).2 ≤ (243 / 1750 : ℚ) := fun hq => by rw [hq] at hmin_01; exact hmin_01 (243 / 1750 : ℚ) (lb_le (by norm_num) (child_ub_k hq_11_51 hminw_11_F_52 (by norm_num)) (child_ub_k hq_02_46 hminw_02_F_48 (by norm_num))) ⟨(-2 : ℤ), (-2 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  obtain ⟨d_10, p4_10, htg_10, hlo_10, hhi_10, hsc_10, hgr_10⟩ := hs 1 0 (by omega) (by omega)
  have hlo_10' : (3 / 20 : ℚ) ≤ (s (1, 0)).2 := by norm_num at hlo_10; linarith only [hlo_10]
  have hhi_10' : (s (1, 0)).2 ≤ (1 / 5 : ℚ) := by norm_num at hhi_10; linarith only [hhi_10]
  obtain ⟨hlb_10, hmin_10, hfail_10⟩ := hgr_10 (by omega)
  simp only [Nat.reduceAdd] at hlb_10 hmin_10 hfail_10
  have ⟨hp4_10, hd_10⟩ := tg_eval hxpos hypos htg_10 (-2 : ℤ) (-2 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc_10 : 2 * (4 : ℚ) ^ (-2 : ℤ) * x ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 2 * (3 : ℚ) ^ (-2 : ℤ) * y ≤ 1 / (5 ^ 1 * 7 ^ 0) := by norm_num; constructor <;> linarith only [hxhi, hyhi]
  have hdrop_10 : ¬ ((if (1 : ℕ) = 0 then e else true) = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * (1 / (5 ^ 1 * 7 ^ 0)) ∧ 4 * (1 / (5 ^ 1 * 7 ^ 0)) < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 / (5 ^ 1 * 7 ^ 0) ∧ 5 * (1 / (5 ^ 1 * 7 ^ 0)) < 12 * (3 : ℚ) ^ j * y)) := fun h => no_j_band hypos (-2 : ℤ) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo]) h.2.2
  rw [if_pos hc_10, if_neg hdrop_10] at hd_10
  have hd_10_eq : d_10 = (-3 : ℤ) := by omega
  subst hd_10_eq
  have hp4_10_eq : p4_10 = true := by rw [hp4_10]; exact decide_eq_true (by norm_num; linarith only [hxhi])
  subst hp4_10_eq
  have hq_10_64 : (s (1, 0)).1 = true := sc_imp_hi false hxpos hypos hsc_10 (fun _ => hhi_10') (-2 : ℤ) (-2 : ℤ) (by norm_num) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hylo])
  have hminw_10_T_65 : (s (1, 0)).1 = true → (s (1, 0)).2 ≤ (3 / 20 : ℚ) := fun hq => by rw [hq] at hmin_10; exact hmin_10 (3 / 20 : ℚ) (lb_le (by norm_num) (child_ub_k hq_20_55 hminw_20_T_57 (by norm_num)) (child_ub_k hq_11_51 hminw_11_F_52 (by norm_num))) ⟨(-2 : ℤ), (-2 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩
  have ⟨_, hd0⟩ := tg_eval hxpos hypos htg0 (0 : ℤ) (0 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hyhi]) (by norm_num; linarith only [hylo])
  have hc0 : ¬ (2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1) := by norm_num; intro h1; linarith only [h1, hxlo]
  have hdrop0 : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧ (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := fun h => no_zpow_band (by norm_num) hxpos (1 : ℤ) (by norm_num; linarith only [hxhi]) (by norm_num; linarith only [hxlo]) h.2.1
  rw [if_neg hc0, if_neg hdrop0] at hd0
  have hd0_eq : d0 = (0 : ℤ) := by omega
  subst hd0_eq
  exact hno false (8192 / 8575 : ℚ) (lb_le (by norm_num) (child_ub_k hq_10_64 hminw_10_T_65 (by norm_num)) (child_ub_k hq_01_60 hminw_01_T_61 (by norm_num))) (by norm_num) ⟨(0 : ℤ), (0 : ℤ), by simp, by norm_num; linarith only [hxhi], by norm_num; linarith only [hxlo], by norm_num; linarith only [hyhi], by norm_num; linarith only [hylo]⟩


theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro e x y hxlo hxhi hylo hyhi hsol
  by_cases hcy : y ≤ (3 / 5 : ℚ)
  · exact refute_box_lo e x y hxlo hxhi hylo hcy hsol
  · exact refute_box_hi e x y hxlo hxhi (lt_of_not_ge hcy) hyhi hsol
