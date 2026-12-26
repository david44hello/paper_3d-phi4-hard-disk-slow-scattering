-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
public import HardDiskScattering.Proofs.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace HardDiskScattering.Proofs

open Filter Topology MeasureTheory

/-! ## Section 5: The Theory in Two Dimensions (Theorems 5.1 & 5.2) -/

/-- Section 5 mass-parity threshold arithmetic ("When `s` is a phase"):
If `mSharp ≤ 3 m` (since 3 odd particles of mass `m` fill `[3m, ∞)`), then every multiparticle
even state other than a pair of two particles in `K` has mass at least `m + mSharp`:
(i) two odd particles not both of mass `m` have mass `≥ m + mSharp`;
(ii) two even particles (each `≥ 2m`), two odd + one even, and four odd particles all have
mass `≥ 4m ≥ m + mSharp`. -/
lemma even_threshold_elastic_channel {m mSharp : ℝ} (_hm : 0 < m)
    (_hmSharp_gt : m < mSharp) (hmSharp_le : mSharp ≤ 3 * m) :
    m + mSharp ≤ 4 * m ∧
    (∀ m₁ m₂ : ℝ, (m ≤ m₁ ∧ mSharp ≤ m₂) ∨ (mSharp ≤ m₁ ∧ m ≤ m₂) → m + mSharp ≤ m₁ + m₂) ∧
    (∀ e₁ e₂ : ℝ, 2 * m ≤ e₁ → 2 * m ≤ e₂ → m + mSharp ≤ e₁ + e₂) ∧
    (∀ o₁ o₂ e₁ : ℝ, m ≤ o₁ → m ≤ o₂ → 2 * m ≤ e₁ → m + mSharp ≤ o₁ + o₂ + e₁) ∧
    (∀ o₁ o₂ o₃ o₄ : ℝ, m ≤ o₁ → m ≤ o₂ → m ≤ o₃ → m ≤ o₄ → m + mSharp ≤ o₁ + o₂ + o₃ + o₄) := by
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · intro e₁ e₂ h1 h2; linarith
  · intro o₁ o₂ e₁ h1 h2 h3; linarith
  · intro o₁ o₂ o₃ o₄ h1 h2 h3 h4; linarith

/-- Theorem 5.1 (`line12:main`, 2D `φ⁴` Scattering):
For every `ε > 0`, the scattering phase `s(k)` differs from `1` on a subset of `(0, ε)` of
strictly positive Lebesgue measure. -/
theorem thm_5_1_scattering_2d (T : TwoDimInputs) :
    ∀ ε : ℝ, 0 < ε →
      0 < volume {k : ℝ | k ∈ Set.Ioo (0 : ℝ) ε ∧ T.s k ≠ 1} := by
  intro ε hε
  by_contra hle
  have hzero : volume {k : ℝ | k ∈ Set.Ioo (0 : ℝ) ε ∧ T.s k ≠ 1} = 0 :=
    le_antisymm (le_of_not_gt hle) bot_le
  have hae : ∀ᵐ k : ℝ ∂volume, k ∈ Set.Ioo (0 : ℝ) ε → T.s k = 1 := by
    rw [ae_iff]
    convert hzero using 1
    congr 1
    ext k
    simp [and_assoc]
  rcases T.hGoel223_2d_vanish ε hε hae with ⟨z, hz0, hz2, hJz⟩
  rcases T.hstrict_2d z hz0 hz2 with ⟨hden, hJle⟩
  have hneg : -(2 * T.Z ^ 4) / (2 * T.B2D z + T.C_rest + 2 / (3 * T.lam)) < 0 := by
    apply div_neg_of_neg_of_pos _ hden
    have : 0 < T.Z ^ 4 := pow_pos T.hZ 4
    linarith
  linarith

/-- Step 4 of Theorem 5.2 (Eq. (5.7) from classical half-disk Poisson formula by even symmetry):
Since `Re(conj(s(-k))) = Re(s(-k))`, folding `∫_{-δ₁}^{δ₁}` over `(-δ₁, 0)` and `(0, δ₁)`
yields `|poissonMean2D T.s T.δ₁ κ - (1 + J_0(z)/(4 Z² κ z))| ≤ T.C_P * κ`. -/
lemma lem_5_1_poisson_2d (T : TwoDimInputs) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < T.δ₁) :
    |poissonMean2D T.s T.δ₁ κ -
      (1 + T.J0 (2 * Real.sqrt (T.m ^ 2 - κ ^ 2)) /
        (4 * T.Z ^ 2 * κ * (2 * Real.sqrt (T.m ^ 2 - κ ^ 2))))| ≤ T.C_P * κ := by
  have hP := T.hPoisson_halfdisk_2d κ hκ0 hκ1
  let f : ℝ → ℝ := fun k => (if 0 < k then T.s k else star (T.s (-k))).re / (k ^ 2 + κ ^ 2)
  have hf_int_pos : IntegrableOn (fun k : ℝ => (T.s k).re / (k ^ 2 + κ ^ 2))
      (Set.Ioo (0 : ℝ) T.δ₁) volume := by
    have hinv : Continuous (fun k : ℝ => (k ^ 2 + κ ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun k => by positivity)
    have hmeas : AEStronglyMeasurable (fun k : ℝ => (T.s k).re / (k ^ 2 + κ ^ 2))
        (volume.restrict (Set.Ioo (0 : ℝ) T.δ₁)) := by
      simpa [div_eq_mul_inv, Pi.mul_def] using
        (Complex.continuous_re.comp_aestronglyMeasurable T.hs_meas.restrict).mul hinv.aestronglyMeasurable
    have hdom : IntegrableOn (fun _ : ℝ => (κ ^ 2)⁻¹) (Set.Ioo (0 : ℝ) T.δ₁) volume :=
      integrableOn_const (by simp [Real.volume_Ioo])
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae T.hs_le_one, ae_restrict_mem measurableSet_Ioo] with k hle hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < k ^ 2 + κ ^ 2)]
    have hre : |(T.s k).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) (hle hk.1)
    calc
      |(T.s k).re| / (k ^ 2 + κ ^ 2) ≤ 1 / (k ^ 2 + κ ^ 2) := by gcongr
      _ ≤ 1 / κ ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hκ0) (by linarith [sq_nonneg k])
      _ = (κ ^ 2)⁻¹ := one_div _
  have hf_eq_pos : (∫ k in Set.Ioo (0 : ℝ) T.δ₁, f k) =
      ∫ k in Set.Ioo (0 : ℝ) T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun k hk => ?_
    dsimp [f]; simp [hk.1]
  have hf_eq_neg : (∫ k in Set.Ioo (-T.δ₁) (0 : ℝ), f k) =
      ∫ k in Set.Ioo (0 : ℝ) T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2) := by
    have h1 : (∫ k in Set.Ioo (-T.δ₁) (0 : ℝ), f k) =
        ∫ k in Set.Ioo (-T.δ₁) (0 : ℝ), (T.s (-k)).re / ((-k) ^ 2 + κ ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun k hk => ?_
      dsimp [f]; rw [ite_eq_right (not_lt.mpr hk.2.le)]; simp
    rw [h1]
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioo (0 : ℝ) T.δ₁ = Set.Ioo (-T.δ₁) (0 : ℝ) := by
      ext x; simp [Set.mem_Ioo]
    rw [← hpre]
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ => (T.s x).re / (x ^ 2 + κ ^ 2)) (Set.Ioo (0 : ℝ) T.δ₁)
    simpa [Function.comp_def] using h
  have hf_int_neg : IntegrableOn f (Set.Ioo (-T.δ₁) (0 : ℝ)) volume := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioo (0 : ℝ) T.δ₁ = Set.Ioo (-T.δ₁) (0 : ℝ) := by
      ext x; simp [Set.mem_Ioo]
    have hcomp : IntegrableOn (fun k : ℝ => (T.s (-k)).re / ((-k) ^ 2 + κ ^ 2))
        (Set.Ioo (-T.δ₁) (0 : ℝ)) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hf_int_pos
    refine hcomp.congr_fun (fun k hk => ?_) measurableSet_Ioo
    dsimp [f]; simp [not_lt.mpr hk.2.le]
  have hf_int_p : IntegrableOn f (Set.Ioo (0 : ℝ) T.δ₁) volume :=
    hf_int_pos.congr_fun (fun k hk => by dsimp [f]; simp [hk.1]) measurableSet_Ioo
  have hsplit : (∫ k in Set.Ioo (-T.δ₁) T.δ₁, f k) =
      2 * ∫ k in Set.Ioo (0 : ℝ) T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2) := by
    have hae : (Set.Ioo (-T.δ₁) (0 : ℝ) ∪ Set.Ioo (0 : ℝ) T.δ₁ : Set ℝ) =ᵐ[volume]
        Set.Ioo (-T.δ₁) T.δ₁ := by
      have hdiff : Set.Ioo (-T.δ₁) T.δ₁ \ (Set.Ioo (-T.δ₁) (0 : ℝ) ∪ Set.Ioo (0 : ℝ) T.δ₁) ⊆ {0} := by
        intro x ⟨hx, hnot⟩
        simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
        simp only [Set.mem_singleton_iff]
        rcases lt_trichotomy x 0 with hlt | heq | hgt
        · exfalso; rcases hnot.1 with h | h <;> linarith [hx.1]
        · exact heq
        · exfalso; rcases hnot.2 with h | h <;> linarith [hx.2]
      have hsub : Set.Ioo (-T.δ₁) (0 : ℝ) ∪ Set.Ioo (0 : ℝ) T.δ₁ ⊆ Set.Ioo (-T.δ₁) T.δ₁ := by
        intro x hx; rcases hx with h | h <;> constructor <;> linarith [h.1, h.2, T.hδ₁]
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub ▸ Set.Subset.refl _) measure_empty,
              measure_mono_null hdiff (measure_singleton 0)⟩
    rw [← setIntegral_congr_set hae]
    have hdisj : Disjoint (Set.Ioo (-T.δ₁) (0 : ℝ)) (Set.Ioo (0 : ℝ) T.δ₁) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2.le h2.1
    rw [setIntegral_union hdisj measurableSet_Ioo hf_int_neg hf_int_p, hf_eq_neg, hf_eq_pos]
    ring
  have hfold : (κ / Real.pi) * (∫ k in Set.Ioo (-T.δ₁) T.δ₁, f k) = poissonMean2D T.s T.δ₁ κ := by
    rw [hsplit]; unfold poissonMean2D; ring
  rw [← hfold]
  exact hP

/-- Step 5 of Theorem 5.2: exact 2D `K₀²` bubble upper bound on `(2m - δ₀, 2m)`:
`B_2D(z) ≤ Z² / (4 z κ) + C_B` (using `bubble2DExact_eq` and `arctan t < π / 2`). -/
lemma bessel_2d_bubble_bound (T : TwoDimInputs) {z : ℝ} (hz0 : 2 * T.m - T.δ₀ < z) (hz2 : z < 2 * T.m) :
    T.B2D z ≤ T.Z ^ 2 / (4 * z * relKappa T.m z) + T.C_B := by
  have hz_pos : 0 < z := by linarith [T.hm, T.hδ₀_lt]
  have hκ : 0 < relKappa T.m z := Real.sqrt_pos.mpr (by nlinarith [T.hm])
  have harctan : Real.arctan (z / (2 * relKappa T.m z)) ≤ Real.pi / 2 :=
    (Real.arctan_lt_pi_div_two _).le
  have hcoef_nn : 0 ≤ T.Z ^ 2 / (2 * Real.pi * z * relKappa T.m z) := by
    have : 0 < Real.pi := Real.pi_pos
    positivity
  calc
    T.B2D z ≤ T.Z ^ 2 * bubble2DExact T.m z + T.C_B := T.hB2D_asymp z hz0 hz2
    _ = (T.Z ^ 2 / (2 * Real.pi * z * relKappa T.m z)) *
          Real.arctan (z / (2 * relKappa T.m z)) + T.C_B := by
        rw [bubble2DExact_eq T.hm hz_pos hz2]; ring
    _ ≤ (T.Z ^ 2 / (2 * Real.pi * z * relKappa T.m z)) * (Real.pi / 2) + T.C_B := by
      gcongr
    _ = T.Z ^ 2 / (4 * z * relKappa T.m z) + T.C_B := by
      field_simp [Real.pi_ne_zero, hz_pos.ne', hκ.ne']
      ring

/-- Step 5 of Theorem 5.2: strict below-threshold amplitude bound Eq. (5.7):
there exist `C, δ > 0` such that for all `0 < κ < δ` (with `z = 2√(m² - κ²)`),
`1 + J_0(z) / (4 Z² κ z) ≤ C κ`, and in particular `-J_0(z) ≥ 2 Z² m κ` for small `κ`. -/
theorem lem_5_2_strict_S_bound (T : TwoDimInputs) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ T.δ₁ ∧
      (∀ κ : ℝ, 0 < κ → κ < δ →
        let z := 2 * Real.sqrt (T.m ^ 2 - κ ^ 2)
        1 + T.J0 z / (4 * T.Z ^ 2 * κ * z) ≤ C * κ ∧
        2 * T.Z ^ 2 * T.m * κ ≤ -T.J0 z) := by
  let C_tot : ℝ := 2 * T.C_B + T.C_rest + 2 / (3 * T.lam)
  have hC_tot : 0 < C_tot := by
    have : 0 < 2 / (3 * T.lam) := by positivity [T.hlam]
    linarith [T.hC_B, T.hC_rest]
  let C_1 : ℝ := (4 * T.m * C_tot) / T.Z ^ 2
  have hC_1 : 0 < C_1 := by positivity [T.hm, T.hZ]
  let δ : ℝ := min (min T.δ₁ (min (T.m / 2) (Real.sqrt (T.m * T.δ₀ / 2)))) (1 / (2 * C_1))
  have hδ : 0 < δ := by
    apply lt_min (lt_min T.hδ₁ (lt_min (by linarith [T.hm])
      (Real.sqrt_pos.mpr (by positivity [T.hm, T.hδ₀]))))
    positivity
  have hδ_le : δ ≤ T.δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  refine ⟨C_1, δ, hC_1, hδ, hδ_le, ?_⟩
  intro κ hκ0 hκδ
  dsimp only
  have hκm2 : κ < T.m / 2 := lt_of_lt_of_le hκδ
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hκδ0 : κ < Real.sqrt (T.m * T.δ₀ / 2) := lt_of_lt_of_le hκδ
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hκC : κ < 1 / (2 * C_1) := lt_of_lt_of_le hκδ (min_le_right _ _)
  set z := 2 * Real.sqrt (T.m ^ 2 - κ ^ 2)
  have hsub_pos : 0 < T.m ^ 2 - κ ^ 2 := by nlinarith [T.hm]
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hz2 : z < 2 * T.m := by
    dsimp [z]
    have hlt : Real.sqrt (T.m ^ 2 - κ ^ 2) < T.m := by
      rw [Real.sqrt_lt' T.hm]
      nlinarith
    linarith
  have hz_ge : T.m ≤ z := by
    dsimp [z]
    have hge : T.m / 2 ≤ Real.sqrt (T.m ^ 2 - κ ^ 2) := by
      rw [Real.le_sqrt (by linarith [T.hm]) hsub_pos.le]
      nlinarith [T.hm]
    linarith
  have hz_δ0 : 2 * T.m - T.δ₀ < z := by
    have hκ2 : κ ^ 2 < T.m * T.δ₀ / 2 := by
      have hsq : κ ^ 2 < (Real.sqrt (T.m * T.δ₀ / 2)) ^ 2 :=
        pow_lt_pow_left₀ hκδ0 hκ0.le (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity [T.hm, T.hδ₀])] at hsq
    have h1 : (2 * T.m - T.δ₀) ^ 2 < z ^ 2 := by
      dsimp [z]; rw [mul_pow, Real.sq_sqrt hsub_pos.le]
      nlinarith [T.hm, T.hδ₀, T.hδ₀_lt]
    nlinarith [T.hm, T.hδ₀_lt]
  have hrelκ : relKappa T.m z = κ := by
    unfold relKappa
    dsimp [z]
    have hsq : (2 * Real.sqrt (T.m ^ 2 - κ ^ 2)) ^ 2 / 4 = T.m ^ 2 - κ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsub_pos.le]; ring
    rw [hsq]
    simp [Real.sqrt_sq hκ0.le]
  have hB_ub : T.B2D z ≤ T.Z ^ 2 / (4 * z * κ) + T.C_B := by
    simpa [hrelκ] using bessel_2d_bubble_bound T hz_δ0 hz2
  rcases T.hstrict_2d z hz_δ0 hz2 with ⟨hden_pos, hJ_le⟩
  have hden_ub : 2 * T.B2D z + T.C_rest + 2 / (3 * T.lam) ≤
      T.Z ^ 2 / (2 * z * κ) + C_tot := by
    dsimp [C_tot]
    have : 2 * (T.Z ^ 2 / (4 * z * κ)) = T.Z ^ 2 / (2 * z * κ) := by ring
    linarith
  have hden2_pos : 0 < T.Z ^ 2 / (2 * z * κ) + C_tot := lt_of_lt_of_le hden_pos hden_ub
  have hJ_le2 : T.J0 z ≤ -(2 * T.Z ^ 4) / (T.Z ^ 2 / (2 * z * κ) + C_tot) := by
    refine le_trans hJ_le ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ub
  -- Now algebra: `1 + J_0(z) / (4 Z² κ z) ≤ 1 - Z² / (2 κ z * (Z²/(2 z κ) + C_tot))`
  -- `= 2 κ z C_tot / (Z² + 2 κ z C_tot) ≤ (2 z C_tot / Z²) * κ ≤ (4 m C_tot / Z²) * κ = C_1 κ`!
  have hZ2_pos : 0 < T.Z ^ 2 := sq_pos_of_pos T.hZ
  have h4pos : 0 < 4 * T.Z ^ 2 * κ * z := by positivity
  have hS_le : 1 + T.J0 z / (4 * T.Z ^ 2 * κ * z) ≤ C_1 * κ := by
    have hstep1 :
        1 + T.J0 z / (4 * T.Z ^ 2 * κ * z) ≤
          1 + (-(2 * T.Z ^ 4) / (T.Z ^ 2 / (2 * z * κ) + C_tot)) / (4 * T.Z ^ 2 * κ * z) := by
      gcongr
    have hstep2 :
        1 + (-(2 * T.Z ^ 4) / (T.Z ^ 2 / (2 * z * κ) + C_tot)) / (4 * T.Z ^ 2 * κ * z) =
          (2 * z * κ * C_tot) / (T.Z ^ 2 + 2 * z * κ * C_tot) := by
      have hd1 : T.Z ^ 2 + 2 * z * κ * C_tot ≠ 0 := by positivity
      have hd2 : T.Z ^ 2 / (2 * z * κ) + C_tot ≠ 0 := hden2_pos.ne'
      field_simp [h4pos.ne', hd2, hd1, hz0.ne', hκ0.ne', T.hZ.ne']
      ring
    have hstep3 :
        (2 * z * κ * C_tot) / (T.Z ^ 2 + 2 * z * κ * C_tot) ≤ (2 * z * κ * C_tot) / T.Z ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) hZ2_pos
      have : 0 ≤ 2 * z * κ * C_tot := by positivity
      linarith
    have hstep4 : (2 * z * κ * C_tot) / T.Z ^ 2 ≤ C_1 * κ := by
      dsimp [C_1]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hZ2_pos]
      nlinarith [hz2, mul_pos hκ0 hC_tot]
    linarith
  have hlower : 2 * T.Z ^ 2 * T.m * κ ≤ -T.J0 z := by
    have hCκ_half : C_1 * κ ≤ 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_1)).mp hκC
      linarith
    have hdiv : T.J0 z / (4 * T.Z ^ 2 * κ * z) ≤ -(1 / 2 : ℝ) := by linarith
    have hmul : T.J0 z ≤ -(1 / 2 : ℝ) * (4 * T.Z ^ 2 * κ * z) :=
      (div_le_iff₀ h4pos).mp hdiv
    nlinarith [hz_ge, hZ2_pos, hκ0]
  exact ⟨hS_le, hlower⟩

/-- Theorem 5.2 (`line12:threshold`, 2D `φ⁴` Threshold Poisson Mean Bound):
There exist `C, δ > 0` such that for all `0 < κ < δ`,
`(2 κ / π) ∫_0^δ Re(s(k)) / (k² + κ²) dk ≤ C κ`. -/
theorem thm_5_2_threshold_2d (T : TwoDimInputs) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ κ : ℝ, 0 < κ → κ < δ → poissonMean2D T.s δ κ ≤ C * κ := by
  rcases lem_5_2_strict_S_bound T with ⟨C1, δ, hC1, hδ, hδ_le, hS⟩
  -- For `δ ≤ δ₁`, the tail `∫_δ^{δ₁} Re(s(k)) / (k² + κ²) dk` has absolute value
  -- `≤ (δ₁ - δ) / δ²` (since `|Re(s(k))| ≤ 1` a.e. and `k² + κ² ≥ δ²` on `(δ, δ₁)`!),
  -- so `(2κ/π) * tail ≤ (2 (δ₁ - δ) / (π δ²)) * κ`!
  let C_tail : ℝ := 2 * (T.δ₁ - δ) / (Real.pi * δ ^ 2)
  have hC_tail : 0 ≤ C_tail := by
    have : 0 ≤ T.δ₁ - δ := sub_nonneg.mpr hδ_le
    positivity [Real.pi_pos, hδ]
  refine ⟨C1 + T.C_P + C_tail, δ, by linarith [hC1, T.hC_P, hC_tail], hδ, ?_⟩
  intro κ hκ0 hκδ
  have hκδ1 : κ < T.δ₁ := lt_of_lt_of_le hκδ hδ_le
  have hP := lem_5_1_poisson_2d T hκ0 hκδ1
  have hS_le := (hS κ hκ0 hκδ).1
  have hmean_δ1 : poissonMean2D T.s T.δ₁ κ ≤ (C1 + T.C_P) * κ := by
    have h1 := (abs_le.mp hP).2
    nlinarith
  -- Compare `poissonMean2D T.s δ κ` with `poissonMean2D T.s T.δ₁ κ`.
  have hint_full :
      IntegrableOn (fun k : ℝ => (T.s k).re / (k ^ 2 + κ ^ 2)) (Set.Ioo (0 : ℝ) T.δ₁) volume := by
    have hmeas : AEStronglyMeasurable (fun k : ℝ => (T.s k).re / (k ^ 2 + κ ^ 2))
        (volume.restrict (Set.Ioo (0 : ℝ) T.δ₁)) :=
      by
        have hinv : Continuous (fun k : ℝ => (k ^ 2 + κ ^ 2)⁻¹) :=
          Continuous.inv₀ (by fun_prop) (fun k => by positivity)
        simpa [div_eq_mul_inv, Pi.mul_def] using (Complex.continuous_re.comp_aestronglyMeasurable T.hs_meas.restrict).mul hinv.aestronglyMeasurable
    have hdom : IntegrableOn (fun _ : ℝ => (κ ^ 2)⁻¹) (Set.Ioo (0 : ℝ) T.δ₁) volume :=
      integrableOn_const (by simp [Real.volume_Ioo])
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae T.hs_le_one, ae_restrict_mem measurableSet_Ioo] with k hle hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < k ^ 2 + κ ^ 2)]
    have hre : |(T.s k).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) (hle hk.1)
    calc
      |(T.s k).re| / (k ^ 2 + κ ^ 2) ≤ 1 / (k ^ 2 + κ ^ 2) := by gcongr
      _ ≤ 1 / κ ^ 2 := by
        apply div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hκ0)
        linarith [sq_nonneg k]
      _ = (κ ^ 2)⁻¹ := one_div _
  have hsplit :
      (∫ k in Set.Ioo (0 : ℝ) T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2)) =
      (∫ k in Set.Ioo (0 : ℝ) δ, (T.s k).re / (k ^ 2 + κ ^ 2)) +
      (∫ k in Set.Ico δ T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2)) := by
    have hunion : Set.Ioo (0 : ℝ) T.δ₁ = Set.Ioo (0 : ℝ) δ ∪ Set.Ico δ T.δ₁ :=
      (Set.Ioo_union_Ico_eq_Ioo hδ hδ_le).symm
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) δ) (Set.Ico δ T.δ₁) :=
      Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h2.1 h1.2)
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
      (hint_full.mono_set (Set.Ioo_subset_Ioo_right hδ_le))
      (hint_full.mono_set (Set.Ico_subset_Ioo_left hδ))]
  -- Bound `- ∫_{Ico δ δ₁} Re(s(k)) / (k² + κ²) dk ≤ (δ₁ - δ) / δ²`.
  have htail_ge :
      -((T.δ₁ - δ) / δ ^ 2) ≤ ∫ k in Set.Ico δ T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2) := by
    have hint_tail : IntegrableOn (fun k : ℝ => (T.s k).re / (k ^ 2 + κ ^ 2)) (Set.Ico δ T.δ₁) volume :=
      hint_full.mono_set (Set.Ico_subset_Ioo_left hδ)
    have hint_c : IntegrableOn (fun _ : ℝ => -(1 / δ ^ 2)) (Set.Ico δ T.δ₁) volume :=
      integrableOn_const (by simp [Real.volume_Ico])
    have hle_int :
        (∫ _ in Set.Ico δ T.δ₁, -(1 / δ ^ 2)) ≤
          ∫ k in Set.Ico δ T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2) := by
      apply setIntegral_mono_ae_restrict hint_c hint_tail
      filter_upwards [ae_restrict_of_ae T.hs_le_one, ae_restrict_mem measurableSet_Ico] with k hle hk
      have hk0 : 0 < k := lt_of_lt_of_le hδ hk.1
      have hre : -1 ≤ (T.s k).re := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) (hle hk0))).1
      have hden_ge : δ ^ 2 ≤ k ^ 2 + κ ^ 2 := by nlinarith [hk.1, hδ, sq_nonneg κ]
      have h1 : -(1 / δ ^ 2) ≤ -(1 / (k ^ 2 + κ ^ 2)) := by
        rw [neg_le_neg_iff]
        exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ) hden_ge
      have h2 : -(1 / (k ^ 2 + κ ^ 2)) ≤ (T.s k).re / (k ^ 2 + κ ^ 2) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hre (by positivity)
      exact le_trans h1 h2
    have hval_c : (∫ _ in Set.Ico δ T.δ₁, -(1 / δ ^ 2)) = -((T.δ₁ - δ) / δ ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hδ_le)]
      ring
    linarith
  unfold poissonMean2D at hmean_δ1 ⊢
  rw [hsplit, mul_add] at hmean_δ1
  have hcoef_pos : 0 < 2 * κ / Real.pi := by positivity [Real.pi_pos]
  have htail_mul : -(C_tail * κ) ≤
      (2 * κ / Real.pi) * ∫ k in Set.Ico δ T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left htail_ge hcoef_pos.le
    have h2 : (2 * κ / Real.pi) * -((T.δ₁ - δ) / δ ^ 2) = -(C_tail * κ) := by
      dsimp [C_tail]; ring
    linarith
  linarith

/-- Corollary of `hPoisson_2d` and `hs_le_one` (for Section 7 in 2D):
`J_0(z) → 0` as `z ↑ 2m`, proved directly from `TwoDimInputs` with ZERO extra assumptions! -/
theorem lem_5_3_J0_tendsto_zero_2d (T : TwoDimInputs) :
    Tendsto T.J0 (𝓝[<] (2 * T.m)) (𝓝 0) := by
  -- For `0 < κ < δ₁`, `|poissonMean2D T.s δ₁ κ| ≤ 1`, so `|1 + J_0(z)/(4 Z² κ z)| ≤ 1 + C_P κ`,
  -- hence `|J_0(z)| ≤ 4 Z² κ z (2 + C_P κ) ≤ 8 Z² m (2 + C_P δ₁) κ → 0` as `z ↑ 2m`!
  have hbound : ∀ κ : ℝ, 0 < κ → κ < T.δ₁ →
      |T.J0 (2 * Real.sqrt (T.m ^ 2 - κ ^ 2))| ≤
        8 * T.Z ^ 2 * T.m * (2 + T.C_P * T.δ₁) * κ := by
    intro κ hκ0 hκδ1
    have hP := lem_5_1_poisson_2d T hκ0 hκδ1
    -- Bound `|poissonMean2D T.s δ₁ κ| ≤ (2κ/π) ∫_0^{δ₁} 1/(k²+κ²) dk = (2/π) arctan(δ₁/κ) ≤ 1`!
    have hint_dom : IntegrableOn (fun k : ℝ => 1 / (k ^ 2 + κ ^ 2)) (Set.Ioo (0 : ℝ) T.δ₁) volume := by
      have hcont : ContinuousOn (fun k : ℝ => 1 / (k ^ 2 + κ ^ 2)) (Set.Icc 0 T.δ₁) := by
        apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro k _; positivity
      exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hpm_le1 : |poissonMean2D T.s T.δ₁ κ| ≤ 1 := by
      unfold poissonMean2D
      rw [abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
      have habs_int :
          |∫ k in Set.Ioo (0 : ℝ) T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2)| ≤
            ∫ k in Set.Ioo (0 : ℝ) T.δ₁, 1 / (k ^ 2 + κ ^ 2) := by
        calc
          |∫ k in Set.Ioo (0 : ℝ) T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2)|
              ≤ ∫ k in Set.Ioo (0 : ℝ) T.δ₁, |(T.s k).re / (k ^ 2 + κ ^ 2)| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ k in Set.Ioo (0 : ℝ) T.δ₁, 1 / (k ^ 2 + κ ^ 2) := by
            have hmeas : AEStronglyMeasurable (fun k : ℝ => |(T.s k).re / (k ^ 2 + κ ^ 2)|)
                (volume.restrict (Set.Ioo (0 : ℝ) T.δ₁)) := by
              have hinv : Continuous (fun k : ℝ => (k ^ 2 + κ ^ 2)⁻¹) :=
                Continuous.inv₀ (by fun_prop) (fun k => by positivity)
              have hm0 : AEStronglyMeasurable (fun k : ℝ => (T.s k).re * (k ^ 2 + κ ^ 2)⁻¹) (volume.restrict (Set.Ioo (0 : ℝ) T.δ₁)) :=
                by simpa [Pi.mul_def] using (Complex.continuous_re.comp_aestronglyMeasurable T.hs_meas.restrict).mul hinv.aestronglyMeasurable
              simpa [div_eq_mul_inv, Function.comp_def] using continuous_abs.comp_aestronglyMeasurable hm0
            have hint_abs : IntegrableOn (fun k : ℝ => |(T.s k).re / (k ^ 2 + κ ^ 2)|)
                (Set.Ioo (0 : ℝ) T.δ₁) volume := by
              refine hint_dom.mono' hmeas ?_
              filter_upwards [ae_restrict_of_ae T.hs_le_one, ae_restrict_mem measurableSet_Ioo]
                with k hle hk
              rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos (by positivity : 0 < k ^ 2 + κ ^ 2)]
              exact div_le_div_of_nonneg_right
                (le_trans (Complex.abs_re_le_norm _) (hle hk.1)) (by positivity)
            apply setIntegral_mono_ae_restrict hint_abs hint_dom
            filter_upwards [ae_restrict_of_ae T.hs_le_one, ae_restrict_mem measurableSet_Ioo]
              with k hle hk
            rw [abs_div, abs_of_pos (by positivity : 0 < k ^ 2 + κ ^ 2)]
            exact div_le_div_of_nonneg_right
              (le_trans (Complex.abs_re_le_norm _) (hle hk.1)) (by positivity)
      have heval :
          ∫ k in Set.Ioo (0 : ℝ) T.δ₁, 1 / (k ^ 2 + κ ^ 2) =
            (1 / κ) * Real.arctan (T.δ₁ / κ) := by
        have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) T.δ₁,
            HasDerivAt (fun x : ℝ => (1 / κ) * Real.arctan (x / κ)) (1 / (k ^ 2 + κ ^ 2)) k := by
          intro k _
          have h1 : HasDerivAt (fun x : ℝ => x / κ) (1 / κ) k :=
            (hasDerivAt_id k).div_const κ
          have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / κ)) (1 / (1 + (k / κ) ^ 2) * (1 / κ)) k := by
            simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (k / κ)).comp k h1
          have h3 := h2.const_mul (1 / κ)
          have hval : 1 / κ * (1 / (1 + (k / κ) ^ 2) * (1 / κ)) = 1 / (k ^ 2 + κ ^ 2) := by
            have hden : 0 < k ^ 2 + κ ^ 2 := by positivity
            have hden2 : 0 < 1 + (k / κ) ^ 2 := by positivity
            field_simp [hκ0.ne', hden.ne', hden2.ne']; ring
          rwa [hval] at h3
        have hint_iv : IntervalIntegrable (fun k : ℝ => 1 / (k ^ 2 + κ ^ 2)) volume 0 T.δ₁ := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le T.hδ₁.le]
          exact hint_dom
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
        rw [intervalIntegral.integral_of_le T.hδ₁.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
        simpa [zero_div, Real.arctan_zero] using hftc
      have hmul :
          (2 * κ / Real.pi) * |∫ k in Set.Ioo (0 : ℝ) T.δ₁, (T.s k).re / (k ^ 2 + κ ^ 2)| ≤
            (2 * κ / Real.pi) * ((1 / κ) * Real.arctan (T.δ₁ / κ)) := by
        rw [← heval]
        exact mul_le_mul_of_nonneg_left habs_int (by positivity [Real.pi_pos])
      have hsimp : (2 * κ / Real.pi) * ((1 / κ) * Real.arctan (T.δ₁ / κ)) =
          (2 / Real.pi) * Real.arctan (T.δ₁ / κ) := by
        field_simp [hκ0.ne', Real.pi_ne_zero]
      have harc : (2 / Real.pi) * Real.arctan (T.δ₁ / κ) ≤ 1 := by
        have hlt := (Real.arctan_lt_pi_div_two (T.δ₁ / κ)).le
        have := mul_le_mul_of_nonneg_left hlt (by positivity [Real.pi_pos] : 0 ≤ 2 / Real.pi)
        have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
        linarith
      linarith
    set z := 2 * Real.sqrt (T.m ^ 2 - κ ^ 2)
    have hsub : 0 < T.m ^ 2 - κ ^ 2 := by nlinarith [T.hδ₁_lt]
    have hz0 : 0 < z := by dsimp [z]; positivity
    have hz2 : z ≤ 2 * T.m := by
      dsimp [z]
      have : Real.sqrt (T.m ^ 2 - κ ^ 2) ≤ T.m := by
        rw [Real.sqrt_le_left T.hm.le]; nlinarith
      linarith
    have hS_abs : |1 + T.J0 z / (4 * T.Z ^ 2 * κ * z)| ≤ 1 + T.C_P * κ := by
      have h1 := abs_sub_le (1 + T.J0 z / (4 * T.Z ^ 2 * κ * z)) (poissonMean2D T.s T.δ₁ κ) 0
      simp only [sub_zero] at h1; rw [abs_sub_comm] at h1
      linarith
    have hdiv_abs : |T.J0 z / (4 * T.Z ^ 2 * κ * z)| ≤ 2 + T.C_P * T.δ₁ := by
      have h1 : |T.J0 z / (4 * T.Z ^ 2 * κ * z)| ≤ |1 + T.J0 z / (4 * T.Z ^ 2 * κ * z)| + 1 := by
        have := abs_sub (1 + T.J0 z / (4 * T.Z ^ 2 * κ * z)) 1
        simpa using this
      nlinarith [T.hC_P, hκδ1]
    have h4pos : 0 < 4 * T.Z ^ 2 * κ * z := by positivity [T.hZ]
    rw [abs_div, abs_of_pos h4pos, div_le_iff₀ h4pos] at hdiv_abs
    calc
      |T.J0 z| ≤ (2 + T.C_P * T.δ₁) * (4 * T.Z ^ 2 * κ * z) := hdiv_abs
      _ ≤ (2 + T.C_P * T.δ₁) * (4 * T.Z ^ 2 * κ * (2 * T.m)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity [T.hC_P, T.hδ₁])
        nlinarith [hz2, sq_pos_of_pos T.hZ, hκ0]
      _ = 8 * T.Z ^ 2 * T.m * (2 + T.C_P * T.δ₁) * κ := by ring
  -- Convert `κ → 0⁺` bound to `z ↑ 2m`.
  have hκ_lim : Tendsto (fun z : ℝ => relKappa T.m z) (𝓝[<] (2 * T.m)) (𝓝 0) := by
    unfold relKappa
    have h1 : Tendsto (fun z : ℝ => T.m ^ 2 - z ^ 2 / 4) (𝓝[<] (2 * T.m)) (𝓝 0) := by
      have hcont : Continuous (fun z : ℝ => T.m ^ 2 - z ^ 2 / 4) := by fun_prop
      have hval : T.m ^ 2 - (2 * T.m) ^ 2 / 4 = 0 := by ring
      simpa [hval] using (hcont.tendsto (2 * T.m)).mono_left nhdsWithin_le_nhds
    simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  let K := 8 * T.Z ^ 2 * T.m * (2 + T.C_P * T.δ₁)
  have hK_lim : Tendsto (fun z : ℝ => K * relKappa T.m z) (𝓝[<] (2 * T.m)) (𝓝 0) := by
    simpa using hκ_lim.const_mul K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK_lim
  have hlt_δ : ∀ᶠ (z : ℝ) in 𝓝[<] (2 * T.m), relKappa T.m z < T.δ₁ :=
    hκ_lim.eventually (gt_mem_nhds T.hδ₁)
  have hz_pos : Set.Ioo (0 : ℝ) (2 * T.m) ∈ 𝓝[<] (2 * T.m) :=
    Ioo_mem_nhdsLT (by linarith [T.hm])
  filter_upwards [hlt_δ, hz_pos] with z hκlt ⟨hz0, hz2⟩
  have hκpos : 0 < relKappa T.m z := Real.sqrt_pos.mpr (by nlinarith [T.hm])
  have hz_eq : 2 * Real.sqrt (T.m ^ 2 - (relKappa T.m z) ^ 2) = z := by
    unfold relKappa
    rw [Real.sq_sqrt (by nlinarith [T.hm] : 0 ≤ T.m ^ 2 - z ^ 2 / 4)]
    have : T.m ^ 2 - (T.m ^ 2 - z ^ 2 / 4) = (z / 2) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  have hb := hbound (relKappa T.m z) hκpos hκlt
  rw [hz_eq] at hb
  simpa [Real.norm_eq_abs, K] using hb

end HardDiskScattering.Proofs
