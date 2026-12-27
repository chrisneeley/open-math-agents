import OMAReductions.R_mo_483282_R2_H2_R1

-- Credit: @chrisneeley

open OMA.S_mo_483282
open scoped BigOperators

private lemma partialAt_const {n : ℕ} (c : ℝ) (p : Point n) (i : Fin n) :
    partialAt (fun _ : Point n => c) p i = 0 := by
  simp [partialAt]

private lemma partialAt_eq_of_hasFDerivAt {n : ℕ} {f : Point n → ℝ}
    {L : Point n →L[ℝ] ℝ} {p : Point n} {i : Fin n} (h : HasFDerivAt f L p) :
    partialAt f p i = L (Pi.single i 1) := by
  simp [partialAt, h.fderiv]

private lemma hasFDerivAt_comp_coord {n : ℕ} {g : ℝ → ℝ} {d : ℝ} (k : Fin n) (p : Point n)
    (hg : HasDerivAt g d (p k)) :
    HasFDerivAt (fun y : Point n => g (y k))
      (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) p :=
  hg.comp_hasFDerivAt p (hasFDerivAt_apply k p)

theorem OMA.solution : OMA.R_mo_483282_R2_H2_R1.H1 := by
  intro f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃
  dsimp only
  intro p
  have hf₃' : HasDerivAt f₃ (deriv f₃ (p 1)) (p 1) := (hf₃ (p 1)).hasDerivAt
  have hd_f0 := hasFDerivAt_comp_coord 1 p (hf₀ (p 1))
  have hd_f1 := hasFDerivAt_comp_coord 1 p (hf₁ (p 1))
  have hd_f2 := hasFDerivAt_comp_coord 1 p (hf₂ (p 1))
  have hd_f3 := hasFDerivAt_comp_coord 1 p hf₃'
  have hd_y2 : HasFDerivAt (fun y : Point 4 => y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) p :=
    hasFDerivAt_apply 2 p
  have hd_y3 : HasFDerivAt (fun y : Point 4 => y 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) p :=
    hasFDerivAt_apply 3 p
  have hd_neg_y2_f1 : HasFDerivAt (fun y : Point 4 => -(y 2 * f₁ (y 1))) _ p :=
    (hd_y2.mul hd_f1).neg
  have hd_tr_fn : HasFDerivAt (fun y : Point 4 => -(y 2 ^ 2 * f₂ (y 1) * (2 : ℝ)⁻¹)) _ p :=
    (((hd_y2.pow 2).mul hd_f2).mul_const (2 : ℝ)⁻¹).neg
  have hd_m31 : HasFDerivAt (fun y : Point 4 => -(y 2 ^ 2 * y 3 * f₃ (y 1) * (2 : ℝ)⁻¹)) _ p :=
    ((((hd_y2.pow 2).mul hd_y3).mul hd_f3).mul_const (2 : ℝ)⁻¹).neg
  have htr : (fun y : Point 4 => ∑ i : Fin 4,
      !![f₀ (y 1), 0, -y 2 * f₁ (y 1), 0;
         0, 0, 0, -(y 2)^2 * y 3 * f₃ (y 1) / 2;
         -y 2 * f₁ (y 1), 0, 0, 0;
         0, -(y 2)^2 * y 3 * f₃ (y 1) / 2, 0, -(y 2)^2 * f₂ (y 1) / 2]
      (![1, 0, 2, 3] i) i) =
      fun y : Point 4 => -(y 2 ^ 2 * f₂ (y 1) * (2 : ℝ)⁻¹) := by
    funext y
    simp [Fin.sum_univ_four, div_eq_mul_inv]
  constructor
  · simp [Fin.sum_univ_four]; ring
  · intro j
    rw [htr]
    fin_cases j
    · simp only [Fin.sum_univ_four]
      simp [partialAt_const, div_eq_mul_inv,
        partialAt_eq_of_hasFDerivAt hd_f0,
        partialAt_eq_of_hasFDerivAt hd_neg_y2_f1,
        partialAt_eq_of_hasFDerivAt hd_tr_fn]
    · simp only [Fin.sum_univ_four]
      simp [partialAt_const, div_eq_mul_inv,
        partialAt_eq_of_hasFDerivAt hd_m31,
        partialAt_eq_of_hasFDerivAt hd_tr_fn]
      ring
    · simp only [Fin.sum_univ_four]
      simp [partialAt_const, div_eq_mul_inv,
        partialAt_eq_of_hasFDerivAt hd_neg_y2_f1,
        partialAt_eq_of_hasFDerivAt hd_tr_fn]
      ring
    · simp only [Fin.sum_univ_four]
      simp [partialAt_const, div_eq_mul_inv,
        partialAt_eq_of_hasFDerivAt hd_m31,
        partialAt_eq_of_hasFDerivAt hd_tr_fn]
