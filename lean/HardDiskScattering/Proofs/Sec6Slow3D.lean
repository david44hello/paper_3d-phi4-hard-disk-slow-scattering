-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
public import HardDiskScattering.Proofs.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace HardDiskScattering.Proofs

open Filter Topology MeasureTheory

/-! ## Section 6: Slow Particles in Three Dimensions — First Bounds (Proposition 6.1) -/

/-- Derivative of `Real.sqrt` at any positive real `x > 0`. -/
lemma hasDerivAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hfun : (fun t : ℝ => t ^ (1 / 2 : ℝ)) = Real.sqrt := by
    ext t; exact (Real.sqrt_eq_rpow t).symm
  rw [hfun] at h1
  have hval : (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1) = 1 / (2 * Real.sqrt x) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    ring
  rwa [hval] at h1

/-- Step 3 of Proposition 6.1 (Unitarity algebra, Eq. (6.8)):
If `Z > 0`, `M > 0`, and `‖1 + i J / (8 Z² M)‖ ≤ 1`, then:
(1) `‖J‖² / (16 Z² M) ≤ J.im`,
(2) `0 ≤ J.im`,
(3) `1 - (1 + i J / (8 Z² M)).re = J.im / (8 Z² M)`,
(4) `‖J‖ ≤ 16 Z² M`. -/
theorem lem_6_1_unitarity_algebra {Z M : ℝ} (hZ : 0 < Z) (hM : 0 < M) {J : ℂ}
    (hU : ‖(1 : ℂ) + Complex.I * J / ((8 * Z ^ 2 * M : ℝ) : ℂ)‖ ≤ 1) :
    ‖J‖ ^ 2 / (16 * Z ^ 2 * M) ≤ J.im ∧
    0 ≤ J.im ∧
    1 - ((1 : ℂ) + Complex.I * J / ((8 * Z ^ 2 * M : ℝ) : ℂ)).re = J.im / (8 * Z ^ 2 * M) ∧
    ‖J‖ ≤ 16 * Z ^ 2 * M := by
  set α : ℝ := 8 * Z ^ 2 * M
  have hα : 0 < α := by positivity
  have hre_im :
      ((1 : ℂ) + Complex.I * J / (α : ℂ)).re = 1 - J.im / α ∧
      ((1 : ℂ) + Complex.I * J / (α : ℂ)).im = J.re / α := by
    constructor
    · simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_div]
      ring
    · simp only [Complex.add_im, Complex.one_im, Complex.div_ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  have hnorm_sq :
      ‖(1 : ℂ) + Complex.I * J / (α : ℂ)‖ ^ 2 =
        (1 - J.im / α) ^ 2 + (J.re / α) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_im.1, hre_im.2]
    ring
  have hle1 : (1 - J.im / α) ^ 2 + (J.re / α) ^ 2 ≤ 1 := by
    have h1 : ‖(1 : ℂ) + Complex.I * J / (α : ℂ)‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hU 2
    linarith [hnorm_sq]
  have hJsq : ‖J‖ ^ 2 = J.re ^ 2 + J.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hexpand : ‖J‖ ^ 2 / α ^ 2 ≤ 2 * (J.im / α) := by
    have hrew : (1 - J.im / α) ^ 2 + (J.re / α) ^ 2 =
        1 - 2 * (J.im / α) + (J.re ^ 2 + J.im ^ 2) / α ^ 2 := by
      field_simp [hα.ne']
      ring
    rw [hJsq]
    linarith
  have him_ge : ‖J‖ ^ 2 / (2 * α) ≤ J.im := by
    have hmul := mul_le_mul_of_nonneg_right hexpand (by positivity : 0 ≤ α / 2)
    have h1 : ‖J‖ ^ 2 / α ^ 2 * (α / 2) = ‖J‖ ^ 2 / (2 * α) := by
      field_simp [hα.ne']
    have h2 : 2 * (J.im / α) * (α / 2) = J.im := by
      field_simp [hα.ne']
    linarith
  have him_nn : 0 ≤ J.im := le_trans (by positivity) him_ge
  have hJle : ‖J‖ ≤ 2 * α := by
    have him_le_norm : J.im ≤ ‖J‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm J)
    have hsq : ‖J‖ ^ 2 ≤ 2 * α * ‖J‖ := by
      have h1 : ‖J‖ ^ 2 / (2 * α) ≤ ‖J‖ := le_trans him_ge him_le_norm
      exact (div_le_iff₀ (by linarith)).mp h1 |>.trans_eq (mul_comm _ _)
    nlinarith [norm_nonneg J]
  refine ⟨?_, him_nn, ?_, ?_⟩
  · simpa [α, show 2 * (8 * Z ^ 2 * M) = 16 * Z ^ 2 * M by ring] using him_ge
  · rw [hre_im.1]; ring
  · simpa [α, show 2 * (8 * Z ^ 2 * M) = 16 * Z ^ 2 * M by ring] using hJle

/-- Elementary asymptotic: `x * log(1 / x) → 0` as `x → 0⁺`. -/
lemma tendsto_mul_log_inv_zero :
    Tendsto (fun x : ℝ => x * Real.log (1 / x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hcomp := h1.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_def]
  field_simp [hx.ne']

/-- Elementary asymptotic: `x * (log(1 / x))² → 0` as `x → 0⁺`. -/
lemma tendsto_mul_sq_log_inv_zero :
    Tendsto (fun x : ℝ => x * (Real.log (1 / x)) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => (Real.sqrt x * Real.log (1 / Real.sqrt x)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.sqrt_pos.mpr hx
    have hcomp := tendsto_mul_log_inv_zero.comp hsqrt
    have hpow := hcomp.pow 2
    simpa [Function.comp_def] using hpow
  have hmul : Tendsto (fun x : ℝ => 4 * (Real.sqrt x * Real.log (1 / Real.sqrt x)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsq.const_mul 4
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hlog : Real.log (1 / Real.sqrt x) = (1 / 2 : ℝ) * Real.log (1 / x) := by
    rw [one_div (Real.sqrt x), one_div x, Real.log_inv, Real.log_inv, Real.log_sqrt hx.le]; ring
  rw [hlog, mul_pow, Real.sq_sqrt hx.le]; ring

/-- Elementary asymptotic: `τ * log(1 / κ(m, 2m - τ)) → 0` as `τ → 0⁺`. -/
lemma tendsto_tau_mul_log_inv_relKappa {m : ℝ} (hm : 0 < m) :
    Tendsto (fun τ : ℝ => τ * Real.log (1 / relKappa m (2 * m - τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let K := max 0 (Real.log (4 / (3 * m)))
  have hdom : Tendsto (fun τ : ℝ => τ * Real.log (1 / τ) + K * τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun τ : ℝ => K * τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul K
    simpa using tendsto_mul_log_inv_zero.add h2
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : 0 < m / 2) (by positivity : 0 < 1 / (2 * m)))]
      with τ ⟨hτ0, hτmin⟩
    have hτm2 : τ < m / 2 := lt_of_lt_of_le hτmin (min_le_left _ _)
    have hτ2m : τ < 1 / (2 * m) := lt_of_lt_of_le hτmin (min_le_right _ _)
    have hκp : 0 < relKappa m (2 * m - τ) := Real.sqrt_pos.mpr (by nlinarith)
    have hκ1 : relKappa m (2 * m - τ) < 1 := by
      unfold relKappa; rw [Real.sqrt_lt' zero_lt_one]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * m)).mp hτ2m
      nlinarith
    exact mul_nonneg hτ0.le (Real.log_nonneg (by rw [one_le_div hκp]; exact hκ1.le))
  · filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : 0 < m / 2) (by positivity : 0 < 1 / (2 * m)))]
      with τ ⟨hτ0, hτmin⟩
    have hτm2 : τ < m / 2 := lt_of_lt_of_le hτmin (min_le_left _ _)
    have hτ2m : τ < 1 / (2 * m) := lt_of_lt_of_le hτmin (min_le_right _ _)
    set κ := relKappa m (2 * m - τ)
    have hκp : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
    have hκ1 : κ < 1 := by
      dsimp [κ, relKappa]; rw [Real.sqrt_lt' zero_lt_one]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * m)).mp hτ2m
      nlinarith
    have hκsq : κ ^ 2 = τ * (4 * m - τ) / 4 := by
      dsimp [κ, relKappa]; rw [Real.sq_sqrt (by nlinarith)]; ring
    have hlogκ : Real.log (1 / κ) ≤ Real.log (1 / τ) + K := by
      have h4m3 : 3 * m ≤ 4 * m - τ := by linarith
      have h4m_pos : 0 < 4 * m - τ := by linarith
      have h1 : 1 / κ ^ 2 ≤ (4 / (3 * m)) * (1 / τ) := by
        rw [hκsq, one_div, inv_div, div_mul_div_comm, mul_one,
            div_le_div_iff₀ (by positivity : 0 < τ * (4 * m - τ)) (by positivity)]
        nlinarith
      have h2 : Real.log (1 / κ ^ 2) ≤ Real.log (4 / (3 * m)) + Real.log (1 / τ) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) h1
      have h3 : Real.log (1 / κ ^ 2) = 2 * Real.log (1 / κ) := by
        rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
      have hln : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_le_div hκp]; exact hκ1.le)
      linarith [le_max_right (0 : ℝ) (Real.log (4 / (3 * m)))]
    nlinarith [hτ0]

/-- Elementary asymptotic: `log(1 / κ(m, 2m - τ)) / log(1 / τ) → 1 / 2` as `τ → 0⁺`. -/
lemma tendsto_log_relKappa_div_log_tau {m : ℝ} (hm : 0 < m) :
    Tendsto (fun τ : ℝ => Real.log (1 / relKappa m (2 * m - τ)) / Real.log (1 / τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hlog_top : Tendsto (fun τ : ℝ => Real.log (1 / τ)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun τ : ℝ => (1 : ℝ) / τ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp h1
  have hconst_lim : Tendsto (fun τ : ℝ => Real.log (4 / (4 * m - τ)) / (2 * Real.log (1 / τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun τ : ℝ => Real.log (4 / (4 * m - τ))) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (4 / (4 * m)))) := by
      have hc : ContinuousAt (fun τ : ℝ => Real.log (4 / (4 * m - τ))) 0 := by
        apply ContinuousAt.log
        · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
        · have : 0 < 4 / (4 * m - 0) := by rw [sub_zero]; positivity
          exact this.ne'
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun τ : ℝ => 2 * Real.log (1 / τ)) (𝓝[>] (0 : ℝ)) atTop :=
      hlog_top.const_mul_atTop (by norm_num)
    exact hnum.div_atTop hden
  have hsum : Tendsto (fun τ : ℝ => (1 / 2 : ℝ) + Real.log (4 / (4 * m - τ)) / (2 * Real.log (1 / τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add hconst_lim
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hm zero_lt_one)] with τ ⟨hτ0, hτmin⟩
  have hτm : τ < m := lt_of_lt_of_le hτmin (min_le_left _ _)
  have hτ1 : τ < 1 := lt_of_lt_of_le hτmin (min_le_right _ _)
  have hlogp : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
  set κ := relKappa m (2 * m - τ)
  have hκp : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hκsq : κ ^ 2 = τ * (4 * m - τ) / 4 := by
    dsimp [κ, relKappa]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have h1 : Real.log (1 / κ) = (1 / 2) * (Real.log (1 / τ) + Real.log (4 / (4 * m - τ))) := by
    have h2 : 2 * Real.log (1 / κ) = Real.log (1 / κ ^ 2) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
    have h4m_pos : 0 < 4 * m - τ := by linarith
    have h3 : 1 / κ ^ 2 = (1 / τ) * (4 / (4 * m - τ)) := by
      rw [hκsq]; field_simp [hτ0.ne', h4m_pos.ne']
    rw [h3, Real.log_mul (by positivity) (by positivity)] at h2
    linarith
  rw [h1]
  field_simp [hlogp.ne']

set_option maxHeartbeats 400000 in
/-- Step 4 (Lower bound) of Proposition 6.1, Eq. (6.9a):
There exists `C_lo ≥ 0` such that eventually as `τ → 0⁺`,
`(2 * Lambda3D m Z κ + C_lo)⁻¹ ≤ -J_0(2m - τ)` where `κ = relKappa m (2m - τ)`. -/
theorem lem_6_2_lower_bound_J0 (S : Slow3DInputs) :
    ∃ C_lo : ℝ, 0 ≤ C_lo ∧
      (∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
        let κ := relKappa S.m (2 * S.m - τ)
        0 < 2 * Lambda3D S.m S.Z κ + C_lo ∧
        (2 * Lambda3D S.m S.Z κ + C_lo)⁻¹ ≤ -S.J0 (2 * S.m - τ)) := by
  let C1 : ℝ := (S.C_rem + S.c_lam) / (2 * S.Z ^ 4) +
      (1 / (8 * Real.pi * S.m * S.Z ^ 2)) * max 0 (Real.log (4 * S.m ^ 2)) + 2
  have hC1 : 0 ≤ C1 := by positivity [S.hm, S.hZ, S.hC_rem, S.hc_lam, Real.pi_pos]
  refine ⟨C1 + 1, by linarith, ?_⟩
  have hτ_small : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      0 < τ ∧ τ < min S.r (S.m / 2) ∧ τ < 1 / (2 * S.m) := by
    have h1 : Set.Ioo (0 : ℝ) (min (min S.r (S.m / 2)) (1 / (2 * S.m))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min (lt_min S.hr (by linarith [S.hm])) (by positivity [S.hm]))
    filter_upwards [h1] with τ hτ
    exact ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _), lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
  have hτ_logκ : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      (1 / (8 * Real.pi * S.m ^ 2 * S.Z ^ 2)) * (τ * Real.log (1 / relKappa S.m (2 * S.m - τ))) ≤ 1 := by
    have hlim : Tendsto
        (fun τ : ℝ => (1 / (8 * Real.pi * S.m ^ 2 * S.Z ^ 2)) *
          (τ * Real.log (1 / relKappa S.m (2 * S.m - τ))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := (tendsto_tau_mul_log_inv_relKappa S.hm).const_mul (1 / (8 * Real.pi * S.m ^ 2 * S.Z ^ 2))
      rwa [mul_zero] at h0
    exact hlim.eventually (ge_mem_nhds zero_lt_one)
  -- `C_dir * (m * τ) * (2 Λ(κ) + C1) * (2 Λ(κ) + C1 + 1) ≤ 1` eventually!
  have hτ_dir : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      S.C_dir * (S.m * τ) * (2 * Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) + C1 + 1) ^ 2 ≤ 1 := by
    -- Since `log(1/κ) ≤ log(1/τ) + K`, `τ * (2 Λ(κ) + C1 + 1)² → 0`!
    let a : ℝ := 1 / (8 * Real.pi * S.m * S.Z ^ 2)
    let K : ℝ := max 0 (Real.log (4 / (3 * S.m)))
    let b : ℝ := a * K + C1 + 1
    have hlim_dom : Tendsto (fun τ : ℝ => S.C_dir * (S.m * τ) * (a * Real.log (1 / τ) + b) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hexp : ∀ τ : ℝ,
          S.C_dir * (S.m * τ) * (a * Real.log (1 / τ) + b) ^ 2 =
            (S.C_dir * S.m * a ^ 2) * (τ * (Real.log (1 / τ)) ^ 2) +
            (2 * S.C_dir * S.m * a * b) * (τ * Real.log (1 / τ)) +
            (S.C_dir * S.m * b ^ 2) * τ := fun τ => by ring
      simp_rw [hexp]
      have h1 := tendsto_mul_sq_log_inv_zero.const_mul (S.C_dir * S.m * a ^ 2)
      have h2 := tendsto_mul_log_inv_zero.const_mul (2 * S.C_dir * S.m * a * b)
      have h3 := (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul (S.C_dir * S.m * b ^ 2)
      simpa using (h1.add h2).add h3
    filter_upwards [hlim_dom.eventually (ge_mem_nhds zero_lt_one), hτ_small] with τ hdom ⟨hτ0, hτmin, hτ2m⟩
    have hτm2 : τ < S.m / 2 := lt_of_lt_of_le hτmin (min_le_right _ _)
    set κ := relKappa S.m (2 * S.m - τ)
    have hκp : 0 < κ := Real.sqrt_pos.mpr (by nlinarith [S.hm])
    have hκ1 : κ < 1 := by
      dsimp [κ, relKappa]; rw [Real.sqrt_lt' zero_lt_one]
      have := (lt_div_iff₀ (by positivity [S.hm] : 0 < 2 * S.m)).mp hτ2m
      nlinarith
    have hκsq : κ ^ 2 = τ * (4 * S.m - τ) / 4 := by
      dsimp [κ, relKappa]; rw [Real.sq_sqrt (by nlinarith [S.hm])]; ring
    have hlogκ : Real.log (1 / κ) ≤ Real.log (1 / τ) + K := by
      have h4m3 : 3 * S.m ≤ 4 * S.m - τ := by linarith [S.hm]
      have h4m_pos : 0 < 4 * S.m - τ := by linarith [S.hm]
      have h1 : 1 / κ ^ 2 ≤ (4 / (3 * S.m)) * (1 / τ) := by
        rw [hκsq, one_div, inv_div, div_mul_div_comm, mul_one,
            div_le_div_iff₀ (by positivity : 0 < τ * (4 * S.m - τ)) (by positivity [S.hm])]
        nlinarith
      have h2 : Real.log (1 / κ ^ 2) ≤ Real.log (4 / (3 * S.m)) + Real.log (1 / τ) := by
        rw [← Real.log_mul (by positivity [S.hm]) (by positivity)]
        exact Real.log_le_log (by positivity) h1
      have h3 : Real.log (1 / κ ^ 2) = 2 * Real.log (1 / κ) := by
        rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
      have hln : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_le_div hκp]; exact hκ1.le)
      linarith [le_max_right (0 : ℝ) (Real.log (4 / (3 * S.m)))]
    have h2Lam : 2 * Lambda3D S.m S.Z κ + C1 + 1 ≤ a * Real.log (1 / τ) + b := by
      unfold Lambda3D; dsimp [a, b]
      have ha : 0 ≤ 1 / (8 * Real.pi * S.m * S.Z ^ 2) := by positivity [S.hm, S.hZ, Real.pi_pos]
      have hrew : 2 * (1 / (16 * Real.pi * S.m * S.Z ^ 2) * Real.log (1 / κ)) =
          (1 / (8 * Real.pi * S.m * S.Z ^ 2)) * Real.log (1 / κ) := by ring
      rw [hrew]
      nlinarith
    have hnn : 0 ≤ 2 * Lambda3D S.m S.Z κ + C1 + 1 := by
      unfold Lambda3D
      have hln : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_le_div hκp]; exact hκ1.le)
      positivity [S.hm, S.hZ, Real.pi_pos]
    have hsq : (2 * Lambda3D S.m S.Z κ + C1 + 1) ^ 2 ≤ (a * Real.log (1 / τ) + b) ^ 2 :=
      pow_le_pow_left₀ hnn h2Lam 2
    exact le_trans (mul_le_mul_of_nonneg_left hsq (by positivity [S.hC_dir, S.hm])) hdom
  filter_upwards [hτ_small, hτ_logκ, hτ_dir] with τ ⟨hτ0, hτmin, hτ2m⟩ hlogκ_b hdir_b
  dsimp only
  have hτr : τ < S.r := lt_of_lt_of_le hτmin (min_le_left _ _)
  have hτm2 : τ < S.m / 2 := lt_of_lt_of_le hτmin (min_le_right _ _)
  set z := 2 * S.m - τ
  set κ := relKappa S.m z
  have hz0 : 0 < z := by dsimp [z]; linarith [S.hm]
  have hz2 : z < 2 * S.m := by dsimp [z]; linarith
  have hz_ge : S.m ≤ z := by dsimp [z]; linarith [S.hm]
  have hκp : 0 < κ := Real.sqrt_pos.mpr (by nlinarith [S.hm])
  have hκ1 : κ < 1 := by
    dsimp [κ, relKappa]; rw [Real.sqrt_lt' zero_lt_one]
    have := (lt_div_iff₀ (by positivity [S.hm] : 0 < 2 * S.m)).mp hτ2m
    nlinarith
  have hκsq : κ ^ 2 = τ * (4 * S.m - τ) / 4 := by
    dsimp [κ, relKappa, z]; rw [Real.sq_sqrt (by nlinarith [S.hm])]; ring
  have hLam_nn : 0 ≤ Lambda3D S.m S.Z κ := by
    unfold Lambda3D
    have hln : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_le_div hκp]; exact hκ1.le)
    positivity [S.hm, S.hZ, Real.pi_pos]
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity [S.hm, S.hZ, S.hC_rem, S.hc_lam, Real.pi_pos]
  have hden_pos1 : 0 < 2 * Lambda3D S.m S.Z κ + C1 := by linarith
  have hden_pos2 : 0 < 2 * Lambda3D S.m S.Z κ + (C1 + 1) := by linarith
  refine ⟨hden_pos2, ?_⟩
  -- Bound Yukawa bubble:
  have hyuk := yukawaBubble3D_eq S.hm hz0 hz2
  have hlog_id : Real.log ((2 * S.m + z) / (2 * S.m - z)) =
      2 * Real.log (1 / κ) + Real.log ((4 * S.m - τ) ^ 2 / 4) := by
    have h1 : 2 * S.m + z = 4 * S.m - τ := by dsimp [z]; ring
    have h2 : 2 * S.m - z = τ := by dsimp [z]; ring
    rw [h1, h2]
    have hfrac : (4 * S.m - τ) / τ = (1 / κ) ^ 2 * ((4 * S.m - τ) ^ 2 / 4) := by
      have h4m : 0 < 4 * S.m - τ := by linarith [S.hm]
      rw [one_div, inv_pow, hκsq]; field_simp [hτ0.ne', h4m.ne']
    rw [hfrac, Real.log_mul (by positivity) (by positivity [show 0 < 4 * S.m - τ by linarith [S.hm]]),
        Real.log_pow]
    push_cast; ring
  have hlog_const : Real.log ((4 * S.m - τ) ^ 2 / 4) ≤ max 0 (Real.log (4 * S.m ^ 2)) := by
    refine le_trans ?_ (le_max_right _ _)
    apply Real.log_le_log (by positivity [show 0 < 4 * S.m - τ by linarith [S.hm]])
    nlinarith [S.hm, hτ0]
  have hden_ub :
      2 * (S.Z ^ 2 / (16 * Real.pi ^ 2)) * yukawaBubble3D S.m z + S.C_rem + S.c_lam ≤
        2 * S.Z ^ 4 * (2 * Lambda3D S.m S.Z κ + C1) := by
    rw [hyuk, hlog_id]
    have hcoef : 2 * (S.Z ^ 2 / (16 * Real.pi ^ 2)) * (2 * Real.pi / z) = S.Z ^ 2 / (4 * Real.pi * z) := by
      field_simp [Real.pi_ne_zero, hz0.ne']; ring
    rw [← mul_assoc, hcoef, mul_add]
    have h1z : 1 / z = 1 / (2 * S.m) + τ / (2 * S.m * z) := by
      have hz_def : z = 2 * S.m - τ := rfl
      field_simp [S.hm.ne', hz0.ne']; linarith
    have hpart1 : (S.Z ^ 2 / (4 * Real.pi * z)) * (2 * Real.log (1 / κ)) ≤
        2 * S.Z ^ 4 * (2 * Lambda3D S.m S.Z κ + 1) := by
      have hrew : (S.Z ^ 2 / (4 * Real.pi * z)) * (2 * Real.log (1 / κ)) =
          2 * S.Z ^ 4 * (2 * Lambda3D S.m S.Z κ) +
          2 * S.Z ^ 4 * ((1 / (8 * Real.pi * S.m * z * S.Z ^ 2)) * (τ * Real.log (1 / κ))) := by
        unfold Lambda3D
        have hsep : S.Z ^ 2 / (4 * Real.pi * z) * (2 * Real.log (1 / κ)) =
            (S.Z ^ 2 / (4 * Real.pi) * (1 / z)) * (2 * Real.log (1 / κ)) := by
          field_simp [Real.pi_ne_zero, hz0.ne']
        rw [hsep, h1z, mul_add, add_mul]
        congr 1
        · field_simp [Real.pi_ne_zero, S.hm.ne', S.hZ.ne']; ring
        · field_simp [Real.pi_ne_zero, S.hm.ne', hz0.ne', S.hZ.ne']; ring
      rw [hrew, mul_add, mul_one]
      have hln : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_le_div hκp]; exact hκ1.le)
      have hz_inv : 1 / (8 * Real.pi * S.m * z * S.Z ^ 2) ≤ 1 / (8 * Real.pi * S.m ^ 2 * S.Z ^ 2) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity [S.hm, S.hZ, Real.pi_pos])
        have hpos : 0 < 8 * Real.pi * S.m * S.Z ^ 2 := by positivity [Real.pi_pos, S.hm, S.hZ]
        nlinarith [hz_ge]
      have hle1 : (1 / (8 * Real.pi * S.m * z * S.Z ^ 2)) * (τ * Real.log (1 / κ)) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right hz_inv (mul_nonneg hτ0.le hln)) hlogκ_b
      nlinarith [pow_pos S.hZ 4]
    have hpart2 : (S.Z ^ 2 / (4 * Real.pi * z)) * Real.log ((4 * S.m - τ) ^ 2 / 4) ≤
        2 * S.Z ^ 4 * ((1 / (8 * Real.pi * S.m * S.Z ^ 2)) * max 0 (Real.log (4 * S.m ^ 2))) := by
      have h1 : (S.Z ^ 2 / (4 * Real.pi * z)) * Real.log ((4 * S.m - τ) ^ 2 / 4) ≤
          (S.Z ^ 2 / (4 * Real.pi * z)) * max 0 (Real.log (4 * S.m ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog_const (by positivity [S.hZ, Real.pi_pos])
      have h2 : S.Z ^ 2 / (4 * Real.pi * z) ≤ S.Z ^ 2 / (4 * Real.pi * S.m) := by
        apply div_le_div_of_nonneg_left (sq_nonneg S.Z) (by positivity [S.hm, Real.pi_pos])
        nlinarith [hz_ge, Real.pi_pos]
      have h3 : (S.Z ^ 2 / (4 * Real.pi * S.m)) * max 0 (Real.log (4 * S.m ^ 2)) =
          2 * S.Z ^ 4 * ((1 / (8 * Real.pi * S.m * S.Z ^ 2)) * max 0 (Real.log (4 * S.m ^ 2))) := by
        field_simp [S.hZ.ne', S.hm.ne', Real.pi_ne_zero]; ring
      exact le_trans (le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_max_left _ _))) h3.le
    have hpart3 : S.C_rem + S.c_lam = 2 * S.Z ^ 4 * ((S.C_rem + S.c_lam) / (2 * S.Z ^ 4)) := by
      field_simp [S.hZ.ne']
    dsimp [C1]
    have hZ4 : 0 < 2 * S.Z ^ 4 := by positivity [S.hZ]
    linarith
  rcases S.hstrict_3d τ hτ0 hτr with ⟨hden_str, hstr⟩
  have h1 : (2 * Lambda3D S.m S.Z κ + C1)⁻¹ ≤
      (2 * S.Z ^ 4) / (2 * (S.Z ^ 2 / (16 * Real.pi ^ 2)) * yukawaBubble3D S.m z + S.C_rem + S.c_lam) := by
    have hrew : (2 * Lambda3D S.m S.Z κ + C1)⁻¹ =
        (2 * S.Z ^ 4) / (2 * S.Z ^ 4 * (2 * Lambda3D S.m S.Z κ + C1)) := by
      field_simp [S.hZ.ne', hden_pos1.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left (by positivity [S.hZ]) hden_str hden_ub
  have hdir_le : S.C_dir * (S.m ^ 2 - z ^ 2 / 4) ≤
      (2 * Lambda3D S.m S.Z κ + C1)⁻¹ - (2 * Lambda3D S.m S.Z κ + (C1 + 1))⁻¹ := by
    have hdiff : (2 * Lambda3D S.m S.Z κ + C1)⁻¹ - (2 * Lambda3D S.m S.Z κ + (C1 + 1))⁻¹ =
        1 / ((2 * Lambda3D S.m S.Z κ + C1) * (2 * Lambda3D S.m S.Z κ + (C1 + 1))) := by
      field_simp [hden_pos1.ne', hden_pos2.ne']; ring
    rw [hdiff, le_div_iff₀ (mul_pos hden_pos1 hden_pos2)]
    have hm2_le : S.m ^ 2 - z ^ 2 / 4 ≤ S.m * τ := by
      have : S.m ^ 2 - z ^ 2 / 4 = τ * (4 * S.m - τ) / 4 := by dsimp [z]; ring
      rw [this]; nlinarith [hτ0]
    have hprod_le : (2 * Lambda3D S.m S.Z κ + C1) * (2 * Lambda3D S.m S.Z κ + (C1 + 1)) ≤
        (2 * Lambda3D S.m S.Z κ + C1 + 1) ^ 2 := by nlinarith
    calc
      S.C_dir * (S.m ^ 2 - z ^ 2 / 4) *
          ((2 * Lambda3D S.m S.Z κ + C1) * (2 * Lambda3D S.m S.Z κ + (C1 + 1)))
          ≤ S.C_dir * (S.m * τ) * (2 * Lambda3D S.m S.Z κ + C1 + 1) ^ 2 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hm2_le S.hC_dir) hprod_le
              (mul_pos hden_pos1 hden_pos2).le (by positivity [S.hC_dir, S.hm])
      _ ≤ 1 := hdir_b
  dsimp [Slow3DInputs.J0, z] at hstr ⊢
  linarith

/-- Helper (Section 6.2): `ρ(ε) = (Im J0_bv(2m + ε)) / π` is measurable and a.e. bounded
on `(0, r)`, so the spectral Cauchy integrand `(ρ ε : ℂ) / ((2m + ε : ℂ) - z)` is integrable
on `(0, r)` for every `z : ℂ` with `0 < z.im ∨ z.re < 2 * S.m`. -/
lemma lem_6_2a_spec_integrable (S : Slow3DInputs) :
    AEStronglyMeasurable (fun ε : ℝ => (S.J0_bv (2 * S.m + ε)).im / Real.pi)
      (volume.restrict (Set.Ioo (0 : ℝ) S.r)) ∧
    (∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) S.r)),
      0 ≤ (S.J0_bv (2 * S.m + ε)).im / Real.pi ∧
      (S.J0_bv (2 * S.m + ε)).im / Real.pi ≤ 16 * S.Z ^ 2 * (2 * S.m + S.r) / Real.pi) ∧
    (∀ z : ℂ, 0 < z.im ∨ z.re < 2 * S.m →
      IntegrableOn
        (fun ε : ℝ => (((S.J0_bv (2 * S.m + ε)).im / Real.pi : ℝ) : ℂ) /
          ((((2 * S.m + ε : ℝ) : ℂ)) - z))
        (Set.Ioo (0 : ℝ) S.r) volume) := by
  have hshift : AEStronglyMeasurable (fun ε : ℝ => S.J0_bv (2 * S.m + ε))
      (volume.restrict (Set.Ioo (0 : ℝ) S.r)) :=
    (S.hJ0_bv_meas.comp_measurePreserving (measurePreserving_add_left volume (2 * S.m))).restrict
  have hρ_meas : AEStronglyMeasurable (fun ε : ℝ => (S.J0_bv (2 * S.m + ε)).im / Real.pi)
      (volume.restrict (Set.Ioo (0 : ℝ) S.r)) :=
    (continuous_id.div_const Real.pi).comp_aestronglyMeasurable
      (Complex.continuous_im.comp_aestronglyMeasurable hshift)
  have hρ_bdd : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) S.r)),
      0 ≤ (S.J0_bv (2 * S.m + ε)).im / Real.pi ∧
      (S.J0_bv (2 * S.m + ε)).im / Real.pi ≤ 16 * S.Z ^ 2 * (2 * S.m + S.r) / Real.pi := by
    filter_upwards [ae_restrict_of_ae S.hJ0_bv_unitary, ae_restrict_mem measurableSet_Ioo]
      with ε hU hε
    have hualg := lem_6_1_unitarity_algebra S.hZ (by linarith [S.hm, hε.1]) (hU hε)
    have him_le : (S.J0_bv (2 * S.m + ε)).im ≤ 16 * S.Z ^ 2 * (2 * S.m + S.r) := by
      have h1 : (S.J0_bv (2 * S.m + ε)).im ≤ ‖S.J0_bv (2 * S.m + ε)‖ :=
        le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
      exact le_trans h1 (le_trans hualg.2.2.2 (by nlinarith [S.hZ, hε.2]))
    exact ⟨div_nonneg hualg.2.1 Real.pi_pos.le, div_le_div_of_nonneg_right him_le Real.pi_pos.le⟩
  refine ⟨hρ_meas, hρ_bdd, ?_⟩
  intro z hz
  set M_ρ : ℝ := 16 * S.Z ^ 2 * (2 * S.m + S.r) / Real.pi
  have hM_ρ : 0 ≤ M_ρ := by dsimp [M_ρ]; positivity [S.hZ, S.hm, S.hr, Real.pi_pos]
  -- Lower bound `c_z > 0` on `‖(2m + ε : ℂ) - z‖` for all `ε ∈ (0, r)`:
  have hden_lb : ∃ c_z : ℝ, 0 < c_z ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) S.r,
      c_z ≤ ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ := by
    rcases hz with hzim | hzre
    · refine ⟨z.im, hzim, fun ε _ => ?_⟩
      have him : ((((2 * S.m + ε : ℝ) : ℂ)) - z).im = -z.im := by simp
      have h1 := Complex.abs_im_le_norm ((((2 * S.m + ε : ℝ) : ℂ)) - z)
      rw [him, abs_neg, abs_of_pos hzim] at h1
      exact h1
    · refine ⟨2 * S.m - z.re, sub_pos.mpr hzre, fun ε hε => ?_⟩
      have hre : ((((2 * S.m + ε : ℝ) : ℂ)) - z).re = 2 * S.m + ε - z.re := by simp
      have h1 := Complex.abs_re_le_norm ((((2 * S.m + ε : ℝ) : ℂ)) - z)
      rw [hre, abs_of_pos (by linarith [hε.1])] at h1
      linarith [hε.1]
  rcases hden_lb with ⟨c_z, hc_z, hcz_le⟩
  have hmeas_c : AEStronglyMeasurable
      (fun ε : ℝ => (((S.J0_bv (2 * S.m + ε)).im / Real.pi : ℝ) : ℂ) /
        ((((2 * S.m + ε : ℝ) : ℂ)) - z))
      (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
    have hnum : AEStronglyMeasurable
        (fun ε : ℝ => (((S.J0_bv (2 * S.m + ε)).im / Real.pi : ℝ) : ℂ))
        (volume.restrict (Set.Ioo (0 : ℝ) S.r)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_meas
    have hden_cont : ContinuousOn (fun ε : ℝ => ((((2 * S.m + ε : ℝ) : ℂ)) - z)⁻¹)
        (Set.Ioo (0 : ℝ) S.r) :=
      ContinuousOn.inv₀ (by fun_prop) (fun ε hε => by
        intro heq
        have h0 := hcz_le ε hε
        rw [heq, norm_zero] at h0; linarith)
    simpa [div_eq_mul_inv, Pi.mul_def] using hnum.mul (hden_cont.aestronglyMeasurable measurableSet_Ioo)
  have hconst_int : IntegrableOn (fun _ : ℝ => M_ρ / c_z) (Set.Ioo (0 : ℝ) S.r) volume :=
    integrableOn_const (by simp)
  refine hconst_int.mono' hmeas_c ?_
  filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, hle⟩ hε
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact div_le_div₀ hM_ρ hle hc_z (hcz_le ε hε)

/-- Step 4a (Positivity neighborhood near threshold):
Proves `∃ r₀ ∈ (0, r], ∀ τ ∈ (0, r₀), 0 < -S.J0 (2m - τ)` directly from `lem_6_2_lower_bound_J0`,
eliminating any extra `hpos_r'` hypothesis! -/
theorem lem_6_2b_pos_neighborhood (S : Slow3DInputs) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ S.r ∧ ∀ τ : ℝ, 0 < τ → τ < r₀ → 0 < -S.J0 (2 * S.m - τ) := by
  rcases lem_6_2_lower_bound_J0 S with ⟨C_lo, _, hlow⟩
  rw [eventually_nhdsWithin_iff] at hlow
  rcases Metric.mem_nhds_iff.mp hlow with ⟨δ, hδ, hball⟩
  refine ⟨min (δ / 2) S.r, lt_min (by linarith) S.hr, min_le_right _ _, ?_⟩
  intro τ hτ0 hτlt
  have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ0]
    linarith [lt_of_lt_of_le hτlt (min_le_left _ _)]
  rcases hball hτ_ball hτ0 with ⟨hden, hle⟩
  exact lt_of_lt_of_le (inv_pos.mpr hden) hle

/-- Step 4b (Spectral representation → `nu0 = 0`, `∫ ρ/ε < ∞`, `u0 ≥ 0`, Eq. (6.10), and vertical/real limits):
Proves ALL of `nu0 = 0`, `IntegrableOn (ρ/ε) (Ioo 0 r)`, `∃ u0 ≥ 0` obeying Eq. (6.10) with `C_u := S.C_h`,
`Re J_0(2m + iy) → -u0`, and `J_0(2m - τ) → -u0` directly from `S.hJ0_spec_rep` + `lem_6_2b_pos_neighborhood`! -/
theorem lem_6_2c_spec_to_u_rep (S : Slow3DInputs) :
    S.nu0 = 0 ∧
    IntegrableOn (fun ε : ℝ => ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε)
      (Set.Ioo (0 : ℝ) S.r) volume ∧
    ∃ u0 : ℝ, 0 ≤ u0 ∧
      (∀ τ : ℝ, 0 < τ → τ < S.r →
        |(-S.J0 (2 * S.m - τ)) - (u0 + ∫ ε in Set.Ioo (0 : ℝ) S.r,
          (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ)))| ≤ S.C_h * τ) ∧
      Tendsto (fun y : ℝ => (S.J0_holo (((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ))).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (-u0)) ∧
      Tendsto (fun τ : ℝ => S.J0 (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝 (-u0)) := by
  rcases lem_6_2a_spec_integrable S with ⟨hρ_meas, hρ_bdd, hspec_int⟩
  rcases lem_6_2b_pos_neighborhood S with ⟨r₀, hr₀, hr₀_le, hpos_r₀⟩
  set ρ : ℝ → ℝ := fun ε => (S.J0_bv (2 * S.m + ε)).im / Real.pi
  -- Step 1: Real-axis decomposition `S.J0 (2m - τ) = (h_reg (2m - τ)).re + nu0 / τ + ∫ ρ(ε)/(ε+τ)` for `0 < τ < r`.
  have hreal_rep : ∀ τ : ℝ, 0 < τ → τ < S.r →
      IntegrableOn (fun ε : ℝ => ρ ε / (ε + τ)) (Set.Ioo (0 : ℝ) S.r) volume ∧
      S.J0 (2 * S.m - τ) = (S.h_reg ((2 * S.m - τ : ℝ) : ℂ)).re + S.nu0 / τ +
        ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ) := by
    intro τ hτ0 hτr
    set z : ℂ := ((2 * S.m - τ : ℝ) : ℂ)
    have hz_ball : ‖z - ((2 * S.m : ℝ) : ℂ)‖ < S.r := by
      have h1 : z - ((2 * S.m : ℝ) : ℂ) = ((-τ : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hτ0]; exact hτr
    have hz_re : z.re < 2 * S.m := by dsimp [z]; simp; linarith
    have hint_c := hspec_int z (Or.inr hz_re)
    have hre_int : IntegrableOn (fun ε : ℝ => ρ ε / (ε + τ)) (Set.Ioo (0 : ℝ) S.r) volume := by
      have h1 := Complex.reCLM.integrable_comp hint_c
      refine h1.congr (Eventually.of_forall fun ε => ?_)
      dsimp [z, ρ]
      have hsub : ((((2 * S.m + ε : ℝ) : ℂ)) - ((2 * S.m - τ : ℝ) : ℂ)) = ((ε + τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, ← Complex.ofReal_div]
      exact Complex.ofReal_re _
    have hspec := S.hJ0_spec_rep z hz_ball (Or.inr hz_re)
    have hre := congr_arg Complex.re hspec
    have hre_comm : (∫ ε in Set.Ioo (0 : ℝ) S.r,
        ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).re =
        ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ) := by
      have h1 := (Complex.reCLM.integral_comp_comm hint_c).symm
      rw [show (∫ ε in Set.Ioo (0 : ℝ) S.r, ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).re =
          Complex.reCLM (∫ ε in Set.Ioo (0 : ℝ) S.r,
            (((S.J0_bv (2 * S.m + ε)).im / Real.pi : ℝ) : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z)) from rfl,
          h1]
      apply integral_congr_ae
      refine Eventually.of_forall fun ε => ?_
      dsimp [z, ρ]
      have hsub : ((((2 * S.m + ε : ℝ) : ℂ)) - ((2 * S.m - τ : ℝ) : ℂ)) = ((ε + τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, ← Complex.ofReal_div]
      exact Complex.ofReal_re _
    have hnu_re : ((S.nu0 : ℂ) / (((2 * S.m : ℝ) : ℂ) - z)).re = S.nu0 / τ := by
      have hsub : (((2 * S.m : ℝ) : ℂ) - z) = (τ : ℂ) := by dsimp [z]; push_cast; ring
      rw [hsub, ← Complex.ofReal_div, Complex.ofReal_re]
    refine ⟨hre_int, ?_⟩
    show (S.J0_holo z).re = _
    rw [hre, Complex.add_re, Complex.add_re, hnu_re, hre_comm]
  -- Step 2: Deduce `S.nu0 = 0`!
  have hnu0 : S.nu0 = 0 := by
    have hle : ∀ τ : ℝ, 0 < τ → τ < r₀ →
        S.nu0 ≤ τ * (|(S.h_reg ((2 * S.m : ℝ) : ℂ)).re| + S.C_h * S.r) := by
      intro τ hτ0 hτr₀
      have hτr : τ < S.r := lt_of_lt_of_le hτr₀ hr₀_le
      have hrep := (hreal_rep τ hτ0 hτr).2
      have hneg : S.J0 (2 * S.m - τ) < 0 := by linarith [hpos_r₀ τ hτ0 hτr₀]
      have hint_nn : 0 ≤ ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ) := by
        apply integral_nonneg_of_ae
        filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
        exact div_nonneg hnn (by linarith [hε.1])
      have hlip := (abs_le.mp (S.hh_reg_lip_real τ hτ0 hτr)).1
      have hdiv_le : S.nu0 / τ ≤ |(S.h_reg ((2 * S.m : ℝ) : ℂ)).re| + S.C_h * S.r := by
        have h1 : -(S.h_reg ((2 * S.m - τ : ℝ) : ℂ)).re ≤
            |(S.h_reg ((2 * S.m : ℝ) : ℂ)).re| + S.C_h * S.r := by
          have habs : -(S.h_reg ((2 * S.m : ℝ) : ℂ)).re ≤ |(S.h_reg ((2 * S.m : ℝ) : ℂ)).re| :=
            neg_le_abs _
          have hCr : S.C_h * τ ≤ S.C_h * S.r := mul_le_mul_of_nonneg_left hτr.le S.hC_h
          linarith
        linarith
      exact (div_le_iff₀ hτ0).mp hdiv_le |>.trans_eq (mul_comm _ _)
    have hrhs_lim : Tendsto (fun τ : ℝ => τ * (|(S.h_reg ((2 * S.m : ℝ) : ℂ)).re| + S.C_h * S.r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const _
    have hle0 : S.nu0 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim
      (by filter_upwards [Ioo_mem_nhdsGT hr₀] with τ ⟨h1, h2⟩; exact hle τ h1 h2)
    exact le_antisymm hle0 S.hnu0_nonneg
  -- Step 3: Deduce `IntegrableOn (ρ/ε) (Ioo 0 r)` by Monotone Convergence (`lintegral_iSup'`)!
  set K_bd : ℝ := |(S.h_reg ((2 * S.m : ℝ) : ℂ)).re| + S.C_h * S.r
  have hK_bd : 0 ≤ K_bd := by dsimp [K_bd]; positivity [S.hC_h, S.hr]
  have hint_ub : ∀ τ : ℝ, 0 < τ → τ < r₀ →
      (∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ)) ≤ K_bd := by
    intro τ hτ0 hτr₀
    have hτr : τ < S.r := lt_of_lt_of_le hτr₀ hr₀_le
    have hrep := (hreal_rep τ hτ0 hτr).2
    rw [hnu0, zero_div, add_zero] at hrep
    have hneg : S.J0 (2 * S.m - τ) < 0 := by linarith [hpos_r₀ τ hτ0 hτr₀]
    have hlip := (abs_le.mp (S.hh_reg_lip_real τ hτ0 hτr)).1
    have habs : -(S.h_reg ((2 * S.m : ℝ) : ℂ)).re ≤ |(S.h_reg ((2 * S.m : ℝ) : ℂ)).re| := neg_le_abs _
    have hCr : S.C_h * τ ≤ S.C_h * S.r := mul_le_mul_of_nonneg_left hτr.le S.hC_h
    dsimp [K_bd]; linarith
  have hρ_int : IntegrableOn (fun ε : ℝ => ρ ε / ε) (Set.Ioo (0 : ℝ) S.r) volume := by
    set μ := volume.restrict (Set.Ioo (0 : ℝ) S.r)
    have hρ_div_meas : AEStronglyMeasurable (fun ε : ℝ => ρ ε / ε) μ := by
      have hinv : ContinuousOn (fun ε : ℝ => ε⁻¹) (Set.Ioo (0 : ℝ) S.r) :=
        ContinuousOn.inv₀ continuousOn_id (fun ε hε => hε.1.ne')
      simpa [div_eq_mul_inv, Pi.mul_def] using hρ_meas.mul (hinv.aestronglyMeasurable measurableSet_Ioo)
    let τ_seq : ℕ → ℝ := fun n => r₀ / (2 * (n + 1 : ℝ))
    have hτ_pos : ∀ n : ℕ, 0 < τ_seq n := fun n => by dsimp [τ_seq]; positivity
    have hτ_lt : ∀ n : ℕ, τ_seq n < r₀ := fun n => by
      dsimp [τ_seq]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n + 1 : ℝ))]
      have : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hτ_anti : Antitone τ_seq := by
      intro m n hmn
      dsimp [τ_seq]
      apply div_le_div_of_nonneg_left hr₀.le (by positivity)
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hτ_lim : Tendsto τ_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop (h1.const_mul_atTop (by norm_num))
    let f_seq : ℕ → ℝ → ENNReal := fun n ε => ENNReal.ofReal (ρ ε / (ε + τ_seq n))
    have hf_meas : ∀ n : ℕ, AEMeasurable (f_seq n) μ := fun n =>
      ((hreal_rep (τ_seq n) (hτ_pos n) (lt_of_lt_of_le (hτ_lt n) hr₀_le)).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
    have hf_mono : ∀ᵐ ε : ℝ ∂μ, Monotone (fun n => f_seq n ε) := by
      filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε m n hmn
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_left hnn (by linarith [hε.1, hτ_pos n]) (by linarith [hτ_anti hmn])
    have hf_sup : ∀ᵐ ε : ℝ ∂μ, (⨆ n : ℕ, f_seq n ε) = ENNReal.ofReal (ρ ε / ε) := by
      filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
      apply le_antisymm
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hnn hε.1 (by linarith [hτ_pos n]))
      · have ht : Tendsto (fun n : ℕ => f_seq n ε) atTop (𝓝 (ENNReal.ofReal (ρ ε / ε))) := by
          have h1 : Tendsto (fun n : ℕ => ρ ε / (ε + τ_seq n)) atTop (𝓝 (ρ ε / (ε + 0))) :=
            tendsto_const_nhds.div (tendsto_const_nhds.add hτ_lim) (by linarith [hε.1])
          rw [add_zero] at h1
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        exact le_of_tendsto ht (Eventually.of_forall fun n => le_iSup (fun k => f_seq k ε) n)
    have hlint_le : (∫⁻ ε, ENNReal.ofReal (ρ ε / ε) ∂μ) ≤ ENNReal.ofReal K_bd := by
      rw [← lintegral_congr_ae hf_sup, lintegral_iSup' hf_meas hf_mono]
      refine iSup_le fun n => ?_
      have hint_n := (hreal_rep (τ_seq n) (hτ_pos n) (lt_of_lt_of_le (hτ_lt n) hr₀_le)).1
      have hnn_n : 0 ≤ᵐ[μ] (fun ε => ρ ε / (ε + τ_seq n)) := by
        filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
        exact div_nonneg hnn (by linarith [hε.1, hτ_pos n])
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
      exact ENNReal.ofReal_le_ofReal (hint_ub (τ_seq n) (hτ_pos n) (hτ_lt n))
    have hfin : HasFiniteIntegral (fun ε : ℝ => ρ ε / ε) μ := by
      unfold HasFiniteIntegral
      have hcongr : (∫⁻ ε, ‖ρ ε / ε‖ₑ ∂μ) = ∫⁻ ε, ENNReal.ofReal (ρ ε / ε) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
        exact Real.eNorm_eq_ofReal (div_nonneg hnn hε.1.le)
      rw [hcongr]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    exact ⟨hρ_div_meas, hfin⟩
  -- Step 4: Define `u0 := -(h_reg (2m)).re - ∫_0^r ρ(ε)/ε dε` and prove Eq. (6.10) + real & vertical limits!
  let u0 : ℝ := -(S.h_reg ((2 * S.m : ℝ) : ℂ)).re - ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / ε
  have hu_rep : ∀ τ : ℝ, 0 < τ → τ < S.r →
      |(-S.J0 (2 * S.m - τ)) - (u0 + ∫ ε in Set.Ioo (0 : ℝ) S.r,
        (τ * ρ ε) / (ε * (ε + τ)))| ≤ S.C_h * τ := by
    intro τ hτ0 hτr
    rcases hreal_rep τ hτ0 hτr with ⟨hint_τ, hrep⟩
    rw [hnu0, zero_div, add_zero] at hrep
    have hdiff_int : (∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / ε) -
        (∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ)) =
        ∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ)) := by
      rw [← integral_sub hρ_int hint_τ]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro ε hε
      field_simp [hε.1.ne', (show ε + τ ≠ 0 by linarith [hε.1])]; ring
    have hrew : (-S.J0 (2 * S.m - τ)) -
        (u0 + ∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ))) =
        (S.h_reg ((2 * S.m : ℝ) : ℂ)).re - (S.h_reg ((2 * S.m - τ : ℝ) : ℂ)).re := by
      dsimp [u0]; linarith
    rw [hrew, abs_sub_comm]
    exact S.hh_reg_lip_real τ hτ0 hτr
  -- Real limit `J0 (2m - τ) → -u0` as `τ → 0⁺` via DCT!
  have hreal_lim : Tendsto (fun τ : ℝ => S.J0 (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝 (-u0)) := by
    have hreg_lim : Tendsto (fun τ : ℝ => (S.h_reg ((2 * S.m - τ : ℝ) : ℂ)).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (S.h_reg ((2 * S.m : ℝ) : ℂ)).re) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Ioo_mem_nhdsGT (lt_min S.hr (div_pos hε (show 0 < S.C_h + 1 by linarith [S.hC_h])))] with τ ⟨hτ0, hτmin⟩
      rw [Real.dist_eq]
      have h1 := S.hh_reg_lip_real τ hτ0 (lt_of_lt_of_le hτmin (min_le_left _ _))
      have h2 : τ < ε / (S.C_h + 1) := lt_of_lt_of_le hτmin (min_le_right _ _)
      have h3 : S.C_h * τ < ε := by
        have hm := (lt_div_iff₀ (by linarith [S.hC_h])).mp h2
        nlinarith [S.hC_h]
      linarith
    have hint_lim : Tendsto (fun τ : ℝ => ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / ε)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ε => ρ ε / ε) ?_ ?_ hρ_int ?_
      · filter_upwards [Ioo_mem_nhdsGT S.hr] with τ ⟨hτ0, hτr⟩
        exact (hreal_rep τ hτ0 hτr).1.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        have hτ0 : 0 < τ := hτ
        filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by linarith [hε.1]))]
        exact div_le_div_of_nonneg_left hnn hε.1 (by linarith)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
        have h1 : Tendsto (fun τ : ℝ => ρ ε / (ε + τ)) (𝓝[>] (0 : ℝ)) (𝓝 (ρ ε / (ε + 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
            (by linarith [hε.1])
        simpa using h1
    have hsum := hreg_lim.add hint_lim
    have hval : (S.h_reg ((2 * S.m : ℝ) : ℂ)).re + (∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / ε) = -u0 := by
      dsimp [u0]; ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT S.hr] with τ ⟨hτ0, hτr⟩
    have hrep := (hreal_rep τ hτ0 hτr).2
    rw [hnu0, zero_div, add_zero] at hrep
    exact hrep.symm
  have hu0_nn : 0 ≤ u0 := by
    have hneg_lim : Tendsto (fun τ : ℝ => -S.J0 (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝 u0) := by
      simpa using hreal_lim.neg
    exact ge_of_tendsto hneg_lim (by filter_upwards [Ioo_mem_nhdsGT hr₀] with τ ⟨h1, h2⟩; exact (hpos_r₀ τ h1 h2).le)
  -- Vertical limit `Re J0_holo (2m + iy) → -u0` as `y → 0⁺` via DCT!
  have hiy_lim : Tendsto (fun y : ℝ => (S.J0_holo (((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (-u0)) := by
    have hreg_iy : Tendsto (fun y : ℝ => (S.h_reg (((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ))).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (S.h_reg ((2 * S.m : ℝ) : ℂ)).re) := by
      have hcont_at : ContinuousAt S.h_reg ((2 * S.m : ℝ) : ℂ) :=
        S.hh_reg_cont.continuousAt (Metric.ball_mem_nhds _ S.hr)
      have hpath : Tendsto (fun y : ℝ => ((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 ((2 * S.m : ℝ) : ℂ)) := by
        have hc : Continuous (fun y : ℝ => ((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ)) := by fun_prop
        have hv : ((2 * S.m : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = ((2 * S.m : ℝ) : ℂ) := by simp
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hv] at h0
      exact (Complex.continuous_re.continuousAt.comp hcont_at).tendsto.comp hpath
    have hiy_rep : ∀ y : ℝ, 0 < y → y < S.r →
        IntegrableOn (fun ε : ℝ => ρ ε * ε / (ε ^ 2 + y ^ 2)) (Set.Ioo (0 : ℝ) S.r) volume ∧
        (S.J0_holo (((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ))).re =
          (S.h_reg (((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ))).re +
          ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε * ε / (ε ^ 2 + y ^ 2) := by
      intro y hy0 hyr
      set z : ℂ := ((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ)
      have hz_ball : ‖z - ((2 * S.m : ℝ) : ℂ)‖ < S.r := by
        have h1 : z - ((2 * S.m : ℝ) : ℂ) = Complex.I * (y : ℂ) := by dsimp [z]; ring
        rw [h1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
        exact hyr
      have hz_im : 0 < z.im := by dsimp [z]; simp [hy0]
      have hint_c := hspec_int z (Or.inl hz_im)
      have hpt_re : ∀ ε : ℝ,
          (((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z)).re) = ρ ε * ε / (ε ^ 2 + y ^ 2) := by
        intro ε
        have hsub : (((2 * S.m + ε : ℝ) : ℂ)) - z = (ε : ℂ) - Complex.I * (y : ℂ) := by
          dsimp [z]; push_cast; ring
        rw [hsub, Complex.div_re]
        have hre_d : ((ε : ℂ) - Complex.I * (y : ℂ)).re = ε := by simp
        have him_d : ((ε : ℂ) - Complex.I * (y : ℂ)).im = -y := by simp
        have hnsq : Complex.normSq ((ε : ℂ) - Complex.I * (y : ℂ)) = ε ^ 2 + y ^ 2 := by
          rw [Complex.normSq_apply, hre_d, him_d]; ring
        rw [Complex.ofReal_re, Complex.ofReal_im, hre_d, him_d, hnsq]; ring
      have hre_int : IntegrableOn (fun ε : ℝ => ρ ε * ε / (ε ^ 2 + y ^ 2)) (Set.Ioo (0 : ℝ) S.r) volume :=
        (Complex.reCLM.integrable_comp hint_c).congr (Eventually.of_forall hpt_re)
      have hspec := S.hJ0_spec_rep z hz_ball (Or.inl hz_im.ne')
      have hre := congr_arg Complex.re hspec
      have hre_comm : (∫ ε in Set.Ioo (0 : ℝ) S.r,
          ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).re =
          ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε * ε / (ε ^ 2 + y ^ 2) := by
        have h1 := (Complex.reCLM.integral_comp_comm hint_c).symm
        rw [show (∫ ε in Set.Ioo (0 : ℝ) S.r, ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).re =
            Complex.reCLM (∫ ε in Set.Ioo (0 : ℝ) S.r,
              (((S.J0_bv (2 * S.m + ε)).im / Real.pi : ℝ) : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z)) from rfl,
            h1]
        exact integral_congr_ae (Eventually.of_forall hpt_re)
      rw [hnu0, Complex.ofReal_zero, zero_div, add_zero] at hspec
      refine ⟨hre_int, ?_⟩
      have hre' := congr_arg Complex.re hspec
      rw [hre', Complex.add_re, hre_comm]
    have hint_iy_lim : Tendsto (fun y : ℝ => ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε * ε / (ε ^ 2 + y ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / ε)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ε => ρ ε / ε) ?_ ?_ hρ_int ?_
      · filter_upwards [Ioo_mem_nhdsGT S.hr] with y ⟨hy0, hyr⟩
        exact (hiy_rep y hy0 hyr).1.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with y hy
        filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hε.1])]
        have h1 : ε / (ε ^ 2 + y ^ 2) ≤ 1 / ε := by
          rw [div_le_div_iff₀ (by positivity [hε.1]) hε.1]
          nlinarith [sq_nonneg y]
        calc
          ρ ε * ε / (ε ^ 2 + y ^ 2) = ρ ε * (ε / (ε ^ 2 + y ^ 2)) := by ring
          _ ≤ ρ ε * (1 / ε) := mul_le_mul_of_nonneg_left h1 hnn
          _ = ρ ε / ε := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
        have h1 : Tendsto (fun y : ℝ => ρ ε * ε / (ε ^ 2 + y ^ 2))
            (𝓝[>] (0 : ℝ)) (𝓝 (ρ ε * ε / (ε ^ 2 + (0 : ℝ) ^ 2))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2))
            (by positivity [hε.1])
        have hval : ρ ε * ε / (ε ^ 2 + (0 : ℝ) ^ 2) = ρ ε / ε := by field_simp [hε.1.ne']; ring
        rwa [hval] at h1
    have hsum := hreg_iy.add hint_iy_lim
    have hval : (S.h_reg ((2 * S.m : ℝ) : ℂ)).re + (∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / ε) = -u0 := by
      dsimp [u0]; ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT S.hr] with y ⟨hy0, hyr⟩
    exact (hiy_rep y hy0 hyr).2.symm
  exact ⟨hnu0, hρ_int, u0, hu0_nn, hu_rep, hiy_lim, hreal_lim⟩

/-- Step 4c (Right-side Poisson limit):
From `S.hPoisson_halfdisk` + `lem_6_2c_spec_to_u_rep`, proves the right-side Poisson average
tends to `-u0 / 2` as `y → 0⁺`! -/
theorem lem_6_2d_poisson_right (S : Slow3DInputs) {u0 : ℝ}
    (hnu0 : S.nu0 = 0)
    (hρ_int : IntegrableOn (fun ε : ℝ => ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε)
      (Set.Ioo (0 : ℝ) S.r) volume)
    (hu_rep : ∀ τ : ℝ, 0 < τ → τ < S.r →
      |(-S.J0 (2 * S.m - τ)) - (u0 + ∫ ε in Set.Ioo (0 : ℝ) S.r,
        (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ)))| ≤ S.C_h * τ)
    (hiy_lim : Tendsto (fun y : ℝ => (S.J0_holo (((2 * S.m : ℝ) : ℂ) + Complex.I * (y : ℂ))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (-u0)))
    (hreal_lim : Tendsto (fun τ : ℝ => S.J0 (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝 (-u0))) :
    Tendsto
      (fun y : ℝ => ∫ ε in Set.Ioo (0 : ℝ) S.r,
        (y / (Real.pi * (ε ^ 2 + y ^ 2))) * (S.J0_bv (2 * S.m + ε)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(u0 / 2))) := by
  -- First prove the left-side Poisson integral tends to `-u0 / 2`:
  have hleft_lim : Tendsto
      (fun y : ℝ => ∫ τ in Set.Ioo (0 : ℝ) S.r,
        (y / (Real.pi * (τ ^ 2 + y ^ 2))) * S.J0 (2 * S.m - τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(u0 / 2))) := by
    rcases lem_6_2a_spec_integrable S with ⟨_, hρ_bdd, _⟩
    set ρ : ℝ → ℝ := fun ε => (S.J0_bv (2 * S.m + ε)).im / Real.pi
    set I_ρ : ℝ := ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / ε
    have hI_ρ_nn : 0 ≤ I_ρ := by
      apply integral_nonneg_of_ae
      filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
      exact div_nonneg hnn hε.1.le
    -- Boundedness and measurability of `τ ↦ S.J0 (2m - τ)` on `(0, r)`:
    let M_J0 : ℝ := |u0| + I_ρ + S.C_h * S.r + |u0|
    have hM_J0 : 0 ≤ M_J0 := by dsimp [M_J0]; positivity [S.hC_h, S.hr]
    have hJ0_bdd : ∀ τ ∈ Set.Ioo (0 : ℝ) S.r, |S.J0 (2 * S.m - τ) + u0| ≤ M_J0 := by
      intro τ ⟨hτ0, hτr⟩
      have h1 := hu_rep τ hτ0 hτr
      have hkern_le : |∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ))| ≤ I_ρ := by
        have hkern_nn : 0 ≤ ∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ)) := by
          apply integral_nonneg_of_ae
          filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
          positivity [hε.1]
        rw [abs_of_nonneg hkern_nn]
        have hkern_int : IntegrableOn (fun ε : ℝ => (τ * ρ ε) / (ε * (ε + τ)))
            (Set.Ioo (0 : ℝ) S.r) volume := by
          have hinv : ContinuousOn (fun ε : ℝ => τ / (ε + τ)) (Set.Ioo (0 : ℝ) S.r) :=
            continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1])
          have hmeas : AEStronglyMeasurable (fun ε : ℝ => (τ * ρ ε) / (ε * (ε + τ)))
              (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
            have hm0 : AEStronglyMeasurable (fun ε : ℝ => (τ / (ε + τ)) * (ρ ε / ε))
                (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
              simpa [Pi.mul_def] using (hinv.aestronglyMeasurable measurableSet_Ioo).mul hρ_int.aestronglyMeasurable
            refine hm0.congr (Eventually.of_forall fun ε => ?_)
            dsimp only; rw [div_mul_div_comm, mul_comm (ε + τ) ε]
          refine hρ_int.mono' hmeas ?_
          filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hε.1])]
          have hle : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1])
          calc
            (τ * ρ ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (ρ ε / ε) := by
              rw [div_mul_div_comm, mul_comm (ε + τ) ε]
            _ ≤ 1 * (ρ ε / ε) := mul_le_mul_of_nonneg_right hle (div_nonneg hnn hε.1.le)
            _ = ρ ε / ε := one_mul _
        apply setIntegral_mono_ae_restrict hkern_int hρ_int
        filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
        have hle : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1])
        calc
          (τ * ρ ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (ρ ε / ε) := by
            rw [div_mul_div_comm, mul_comm (ε + τ) ε]
          _ ≤ 1 * (ρ ε / ε) := mul_le_mul_of_nonneg_right hle (div_nonneg hnn hε.1.le)
          _ = ρ ε / ε := one_mul _
      have hCr : S.C_h * τ ≤ S.C_h * S.r := mul_le_mul_of_nonneg_left hτr.le S.hC_h
      have hrew : S.J0 (2 * S.m - τ) + u0 =
          -((-S.J0 (2 * S.m - τ)) - (u0 + ∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ)))) -
          ∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ)) := by ring
      rw [hrew]
      have htri := abs_sub
        (-((-S.J0 (2 * S.m - τ)) - (u0 + ∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ)))))
        (∫ ε in Set.Ioo (0 : ℝ) S.r, (τ * ρ ε) / (ε * (ε + τ)))
      rw [abs_neg] at htri
      dsimp [M_J0]; linarith [abs_nonneg u0]
    have hJ0_meas : AEStronglyMeasurable (fun τ : ℝ => S.J0 (2 * S.m - τ))
        (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
      -- `S.J0 (2m - τ) = (S.h_reg (2m - τ)).re + ∫ ρ/(ε + τ)` on `(0, r)`: first term is continuous, second is antitone!
      have h1_cont : ContinuousOn (fun τ : ℝ => (S.h_reg ((2 * S.m - τ : ℝ) : ℂ)).re) (Set.Ioo (0 : ℝ) S.r) := by
        have hpath : ContinuousOn (fun τ : ℝ => ((2 * S.m - τ : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) S.r) := by fun_prop
        have hmaps : Set.MapsTo (fun τ : ℝ => ((2 * S.m - τ : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) S.r)
            (Metric.ball ((2 * S.m : ℝ) : ℂ) S.r) := by
          intro τ ⟨hτ0, hτr⟩
          rw [Metric.mem_ball, dist_eq_norm]
          have : ((2 * S.m - τ : ℝ) : ℂ) - ((2 * S.m : ℝ) : ℂ) = ((-τ : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hτ0]; exact hτr
        exact Complex.continuous_re.comp_continuousOn (S.hh_reg_cont.comp hpath hmaps)
      have h2_cont : ContinuousOn (fun τ : ℝ => ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ))
          (Set.Ioo (0 : ℝ) S.r) := by
        intro τ₀ ⟨hτ₀_pos, hτ₀_lt⟩
        have hint_of : ∀ τ : ℝ, 0 < τ → IntegrableOn (fun ε : ℝ => ρ ε / (ε + τ)) (Set.Ioo (0 : ℝ) S.r) volume := by
          intro τ hτ
          have hinv : ContinuousOn (fun ε : ℝ => ε / (ε + τ)) (Set.Ioo (0 : ℝ) S.r) :=
            continuousOn_id.div (by fun_prop) (fun ε hε => by linarith [hε.1])
          have hm0 : AEStronglyMeasurable (fun ε : ℝ => ρ ε / (ε + τ)) (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
            have h1 : AEStronglyMeasurable (fun ε : ℝ => (ε / (ε + τ)) * (ρ ε / ε))
                (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
              simpa [Pi.mul_def] using (hinv.aestronglyMeasurable measurableSet_Ioo).mul hρ_int.aestronglyMeasurable
            refine h1.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
            field_simp [hε.1.ne']
          refine hρ_int.mono' hm0 ?_
          filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by linarith [hε.1]))]
          exact div_le_div_of_nonneg_left hnn hε.1 (by linarith)
        have hct : ContinuousAt (fun τ : ℝ => ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ)) τ₀ := by
          refine tendsto_integral_filter_of_dominated_convergence (fun ε => ρ ε / ε) ?_ ?_ hρ_int ?_
          · filter_upwards [Ioo_mem_nhds hτ₀_pos hτ₀_lt] with τ hτ
            exact (hint_of τ hτ.1).aestronglyMeasurable
          · filter_upwards [Ioo_mem_nhds hτ₀_pos hτ₀_lt] with τ hτ
            filter_upwards [hρ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by linarith [hε.1, hτ.1]))]
            exact div_le_div_of_nonneg_left hnn hε.1 (by linarith [hτ.1])
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
            exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by show ε + τ₀ ≠ 0; linarith [hε.1, hτ₀_pos])).tendsto
        exact hct.continuousWithinAt
      have h2_meas : AEStronglyMeasurable (fun τ : ℝ => ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ))
          (volume.restrict (Set.Ioo (0 : ℝ) S.r)) :=
        h2_cont.aestronglyMeasurable measurableSet_Ioo
      have hsum_m := (h1_cont.aestronglyMeasurable measurableSet_Ioo).add h2_meas
      refine hsum_m.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ ⟨hτ0, hτr⟩
      set z : ℂ := ((2 * S.m - τ : ℝ) : ℂ)
      have hz_ball : ‖z - ((2 * S.m : ℝ) : ℂ)‖ < S.r := by
        have h1 : z - ((2 * S.m : ℝ) : ℂ) = ((-τ : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hτ0]; exact hτr
      have hz_re : z.re < 2 * S.m := by dsimp [z]; simp; linarith
      rcases lem_6_2a_spec_integrable S with ⟨_, _, hspec_int⟩
      have hint_c := hspec_int z (Or.inr hz_re)
      have hspec := S.hJ0_spec_rep z hz_ball (Or.inr hz_re)
      rw [hnu0, Complex.ofReal_zero, zero_div, add_zero] at hspec
      have hre := congr_arg Complex.re hspec
      have hre_comm : (∫ ε in Set.Ioo (0 : ℝ) S.r,
          ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).re =
          ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ) := by
        have h1 := (Complex.reCLM.integral_comp_comm hint_c).symm
        rw [show (∫ ε in Set.Ioo (0 : ℝ) S.r, ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).re =
            Complex.reCLM (∫ ε in Set.Ioo (0 : ℝ) S.r,
              (((S.J0_bv (2 * S.m + ε)).im / Real.pi : ℝ) : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z)) from rfl,
            h1]
        apply integral_congr_ae
        refine Eventually.of_forall fun ε => ?_
        dsimp [z, ρ]
        have hsub : ((((2 * S.m + ε : ℝ) : ℂ)) - ((2 * S.m - τ : ℝ) : ℂ)) = ((ε + τ : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub, ← Complex.ofReal_div]
        exact Complex.ofReal_re _
      show (S.h_reg z).re + ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε / (ε + τ) = (S.J0_holo z).re
      rw [hre, Complex.add_re, hre_comm]
    -- Integral of the Poisson kernel `w_y(τ) = y / (π (τ² + y²))` on `(0, r)` equals `(1/π) arctan(r / y) → 1/2`!
    have hker_val : ∀ y : ℝ, 0 < y →
        (∫ τ in Set.Ioo (0 : ℝ) S.r, y / (Real.pi * (τ ^ 2 + y ^ 2))) =
          (1 / Real.pi) * Real.arctan (S.r / y) := by
      intro y hy
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) S.r,
          HasDerivAt (fun x : ℝ => (1 / Real.pi) * Real.arctan (x / y))
            (y / (Real.pi * (τ ^ 2 + y ^ 2))) τ := by
        intro τ _
        have h1 : HasDerivAt (fun x : ℝ => x / y) (1 / y) τ := (hasDerivAt_id τ).div_const y
        have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / y)) (1 / (1 + (τ / y) ^ 2) * (1 / y)) τ := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (τ / y)).comp τ h1
        have h3 := h2.const_mul (1 / Real.pi)
        have hval : 1 / Real.pi * (1 / (1 + (τ / y) ^ 2) * (1 / y)) = y / (Real.pi * (τ ^ 2 + y ^ 2)) := by
          have hd1 : 0 < τ ^ 2 + y ^ 2 := by positivity
          have hd2 : 0 < 1 + (τ / y) ^ 2 := by positivity
          field_simp [Real.pi_ne_zero, hy.ne', hd1.ne', hd2.ne']; ring
        rwa [hval] at h3
      have hw_cont : Continuous (fun τ : ℝ => y / (Real.pi * (τ ^ 2 + y ^ 2))) :=
        continuous_const.div (continuous_const.mul (by fun_prop)) (fun τ => by positivity [Real.pi_pos])
      have hint_iv : IntervalIntegrable (fun τ : ℝ => y / (Real.pi * (τ ^ 2 + y ^ 2))) volume 0 S.r :=
        hw_cont.intervalIntegrable 0 S.r
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
      rw [intervalIntegral.integral_of_le S.hr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      simpa [zero_div, Real.arctan_zero] using hftc
    have hker_lim : Tendsto (fun y : ℝ => (-u0) * (∫ τ in Set.Ioo (0 : ℝ) S.r, y / (Real.pi * (τ ^ 2 + y ^ 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 (-(u0 / 2))) := by
      have harc : Tendsto (fun y : ℝ => (1 / Real.pi) * Real.arctan (S.r / y))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
        have hinv : Tendsto (fun y : ℝ => S.r / y) (𝓝[>] (0 : ℝ)) atTop := by
          have h1 : Tendsto (fun y : ℝ => (1 : ℝ) / y) (𝓝[>] (0 : ℝ)) atTop := by
            simpa [one_div] using tendsto_inv_nhdsGT_zero
          simpa [div_eq_mul_inv] using h1.const_mul_atTop S.hr
        have ha := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hinv
        have hmul := ha.const_mul (1 / Real.pi)
        have hv : 1 / Real.pi * (Real.pi / 2) = 1 / 2 := by field_simp [Real.pi_ne_zero]
        rwa [hv] at hmul
      have hm := harc.const_mul (-u0)
      have hv : (-u0) * (1 / 2 : ℝ) = -(u0 / 2) := by ring
      rw [hv] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hker_val y hy]
    -- Show the difference `∫ w_y(τ) * (J0(2m - τ) + u0) dτ → 0` as `y ↓ 0`!
    have hdiff_lim : Tendsto
        (fun y : ℝ => ∫ τ in Set.Ioo (0 : ℝ) S.r,
          (y / (Real.pi * (τ ^ 2 + y ^ 2))) * (S.J0 (2 * S.m - τ) + u0))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hsmall := (Metric.tendsto_nhds.mp hreal_lim) ε hε
      rw [eventually_nhdsWithin_iff] at hsmall
      rcases Metric.mem_nhds_iff.mp hsmall with ⟨δ₁, hδ₁, hball⟩
      let δ : ℝ := min (δ₁ / 2) (S.r / 2)
      have hδ0 : 0 < δ := lt_min (by linarith) (by linarith [S.hr])
      have hδr : δ < S.r := lt_of_le_of_lt (min_le_right _ _) (by linarith [S.hr])
      have hsmall_δ : ∀ τ ∈ Set.Ioo (0 : ℝ) δ, |S.J0 (2 * S.m - τ) + u0| < ε := by
        intro τ ⟨hτ0, hτδ⟩
        have hmem : τ ∈ Metric.ball (0 : ℝ) δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ0]
          linarith [lt_of_lt_of_le hτδ (min_le_left _ _)]
        have h1 := hball hmem hτ0
        rw [Real.dist_eq, sub_neg_eq_add] at h1; exact h1
      let y₀ : ℝ := ε * Real.pi * δ ^ 2 / (2 * (S.r * M_J0 + 1))
      have hy₀ : 0 < y₀ := by dsimp [y₀]; positivity [Real.pi_pos, S.hr]
      filter_upwards [Ioo_mem_nhdsGT hy₀] with y ⟨hy0, hy_lt⟩
      rw [Real.dist_eq, sub_zero]
      let w : ℝ → ℝ := fun τ => y / (Real.pi * (τ ^ 2 + y ^ 2))
      have hw_pos : ∀ τ : ℝ, 0 < w τ := fun τ => by dsimp [w]; positivity [Real.pi_pos]
      have hw_cont : Continuous w :=
        continuous_const.div (continuous_const.mul (by fun_prop)) (fun τ => by positivity [Real.pi_pos])
      have hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) S.r) volume :=
        hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hprod_int : IntegrableOn (fun τ => w τ * (S.J0 (2 * S.m - τ) + u0))
          (Set.Ioo (0 : ℝ) S.r) volume := by
        have hm0 : AEStronglyMeasurable (fun τ => w τ * (S.J0 (2 * S.m - τ) + u0))
            (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
          simpa [Pi.mul_def] using hw_cont.aestronglyMeasurable.mul (hJ0_meas.add aestronglyMeasurable_const)
        refine (hw_int.const_mul M_J0).mono' hm0 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos τ), mul_comm]
        exact mul_le_mul_of_nonneg_right (hJ0_bdd τ hτ) (hw_pos τ).le
      have hunion : Set.Ioo (0 : ℝ) S.r = Set.Ioo (0 : ℝ) δ ∪ Set.Ico δ S.r :=
        (Set.Ioo_union_Ico_eq_Ioo hδ0 hδr.le).symm
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) δ) (Set.Ico δ S.r) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hprod_int.mono_set (Set.Ioo_subset_Ioo_right hδr.le))
        (hprod_int.mono_set (Set.Ico_subset_Ioo_left hδ0))]
      have hp1 : |∫ τ in Set.Ioo (0 : ℝ) δ, w τ * (S.J0 (2 * S.m - τ) + u0)| ≤ ε / 2 := by
        calc
          |∫ τ in Set.Ioo (0 : ℝ) δ, w τ * (S.J0 (2 * S.m - τ) + u0)|
              ≤ ∫ τ in Set.Ioo (0 : ℝ) δ, |w τ * (S.J0 (2 * S.m - τ) + u0)| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ τ in Set.Ioo (0 : ℝ) δ, ε * w τ := by
              apply setIntegral_mono_ae_restrict
                (hprod_int.mono_set (Set.Ioo_subset_Ioo_right hδr.le)).abs
                ((hw_int.mono_set (Set.Ioo_subset_Ioo_right hδr.le)).const_mul ε)
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
              rw [abs_mul, abs_of_pos (hw_pos τ), mul_comm]
              exact mul_le_mul_of_nonneg_right (hsmall_δ τ hτ).le (hw_pos τ).le
          _ ≤ ∫ τ in Set.Ioo (0 : ℝ) S.r, ε * w τ := by
              apply setIntegral_mono_set (hw_int.const_mul ε)
              · exact Eventually.of_forall fun τ => mul_nonneg hε.le (hw_pos τ).le
              · exact Eventually.of_forall (Set.Ioo_subset_Ioo_right hδr.le)
          _ = ε * ((1 / Real.pi) * Real.arctan (S.r / y)) := by
              rw [integral_const_mul, hker_val y hy0]
          _ ≤ ε * (1 / 2) := by
              apply mul_le_mul_of_nonneg_left _ hε.le
              have h1 := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (S.r / y)).le
                (by positivity [Real.pi_pos] : 0 ≤ 1 / Real.pi)
              have h2 : (1 / Real.pi) * (Real.pi / 2) = 1 / 2 := by field_simp [Real.pi_ne_zero]
              linarith
          _ = ε / 2 := by ring
      have hp2 : |∫ τ in Set.Ico δ S.r, w τ * (S.J0 (2 * S.m - τ) + u0)| < ε / 2 := by
        have hconst_int2 : IntegrableOn (fun _ : ℝ => (y / (Real.pi * δ ^ 2)) * M_J0) (Set.Ico δ S.r) volume :=
          integrableOn_const (by simp)
        have hle_c : |∫ τ in Set.Ico δ S.r, w τ * (S.J0 (2 * S.m - τ) + u0)| ≤
            (S.r - δ) * ((y / (Real.pi * δ ^ 2)) * M_J0) := by
          calc
            |∫ τ in Set.Ico δ S.r, w τ * (S.J0 (2 * S.m - τ) + u0)|
                ≤ ∫ τ in Set.Ico δ S.r, |w τ * (S.J0 (2 * S.m - τ) + u0)| :=
                  abs_integral_le_integral_abs
            _ ≤ ∫ _ in Set.Ico δ S.r, (y / (Real.pi * δ ^ 2)) * M_J0 := by
                apply setIntegral_mono_ae_restrict
                  (hprod_int.mono_set (Set.Ico_subset_Ioo_left hδ0)).abs hconst_int2
                filter_upwards [ae_restrict_mem measurableSet_Ico] with τ hτ
                rw [abs_mul, abs_of_pos (hw_pos τ)]
                have hw_le : w τ ≤ y / (Real.pi * δ ^ 2) := by
                  dsimp [w]
                  apply div_le_div_of_nonneg_left hy0.le (by positivity [Real.pi_pos])
                  have hsq : δ ^ 2 ≤ τ ^ 2 := by nlinarith [hδ0, hτ.1]
                  nlinarith [Real.pi_pos, sq_nonneg y]
                exact mul_le_mul hw_le (hJ0_bdd τ ⟨lt_of_lt_of_le hδ0 hτ.1, hτ.2⟩)
                  (abs_nonneg _) (by positivity [Real.pi_pos])
            _ = (S.r - δ) * ((y / (Real.pi * δ ^ 2)) * M_J0) := by
                rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr hδr.le), smul_eq_mul]
        have hlt_eps : (S.r - δ) * ((y / (Real.pi * δ ^ 2)) * M_J0) < ε / 2 := by
          have h1 : (S.r - δ) * ((y / (Real.pi * δ ^ 2)) * M_J0) ≤
              (S.r * M_J0 + 1) * (y / (Real.pi * δ ^ 2)) := by
            have hfac : 0 ≤ y / (Real.pi * δ ^ 2) := by positivity [Real.pi_pos]
            have h0 : (S.r - δ) * M_J0 ≤ S.r * M_J0 + 1 := by nlinarith [hδ0, hM_J0]
            have hm := mul_le_mul_of_nonneg_right h0 hfac
            linarith
          have h2 : (S.r * M_J0 + 1) * (y / (Real.pi * δ ^ 2)) < ε / 2 := by
            have hden : 0 < Real.pi * δ ^ 2 := by positivity [Real.pi_pos]
            have hden2 : 0 < 2 * (S.r * M_J0 + 1) := by positivity [S.hr]
            dsimp [y₀] at hy_lt
            have hm := (lt_div_iff₀ hden2).mp hy_lt
            rw [mul_div_assoc', div_lt_iff₀ hden]; linarith
          linarith
        linarith
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    -- Combine `hker_lim` and `hdiff_lim`:
    have hsum := hker_lim.add hdiff_lim
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    let w : ℝ → ℝ := fun τ => y / (Real.pi * (τ ^ 2 + y ^ 2))
    have hw_cont : Continuous w :=
      continuous_const.div (continuous_const.mul (by fun_prop)) (fun τ => by positivity [Real.pi_pos])
    have hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) S.r) volume :=
      hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hprod_int : IntegrableOn (fun τ => w τ * (S.J0 (2 * S.m - τ) + u0))
        (Set.Ioo (0 : ℝ) S.r) volume := by
      have hm0 : AEStronglyMeasurable (fun τ => w τ * (S.J0 (2 * S.m - τ) + u0))
          (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
        simpa [Pi.mul_def] using hw_cont.aestronglyMeasurable.mul (hJ0_meas.add aestronglyMeasurable_const)
      refine (hw_int.const_mul M_J0).mono' hm0 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by dsimp [w]; positivity [Real.pi_pos]), mul_comm]
      exact mul_le_mul_of_nonneg_right (hJ0_bdd τ hτ) (by dsimp [w]; positivity [Real.pi_pos])
    rw [← integral_const_mul, ← integral_add (hw_int.const_mul (-u0)) hprod_int]
    apply integral_congr_ae
    refine Eventually.of_forall fun τ => ?_; dsimp [w]; ring
  -- Subtract `hPoisson_halfdisk` and `hleft_lim` from `hiy_lim`!
  have hP := S.hPoisson_halfdisk hnu0 hρ_int
  have hcomb := (hiy_lim.sub hP).sub hleft_lim
  have hval : -u0 - 0 - -(u0 / 2) = -(u0 / 2) := by ring
  rw [hval] at hcomb
  refine hcomb.congr fun y => ?_
  dsimp [Slow3DInputs.J0]; ring

/-- Step 4 (No zero near threshold) of Proposition 6.1:
`∫_0^r ρ(ε) / ε² dε = ∞` (i.e. `¬ IntegrableOn (ρ/ε²) (Ioo 0 r)`). -/
theorem lem_6_3_no_zero (S : Slow3DInputs) :
    ¬ IntegrableOn (fun ε : ℝ => ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε ^ 2)
      (Set.Ioo (0 : ℝ) S.r) volume := by
  intro hint2
  rcases lem_6_2c_spec_to_u_rep S with ⟨hnu0, hρ_int, u0, hu0_nn, hu_rep, hiy_lim, hreal_lim⟩
  have hPoisson_right := lem_6_2d_poisson_right S hnu0 hρ_int hu_rep hiy_lim hreal_lim
  have hu0_zero : u0 = 0 := by
    by_contra hu0_ne
    have hu0_pos : 0 < u0 := lt_of_le_of_ne hu0_nn (Ne.symm hu0_ne)
    let I2 : ℝ := ∫ ε in Set.Ioo (0 : ℝ) S.r, ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε ^ 2
    have hcs_bound : ∀ y : ℝ, 0 < y →
        (∫ ε in Set.Ioo (0 : ℝ) S.r,
          (y / (Real.pi * (ε ^ 2 + y ^ 2))) * (S.J0_bv (2 * S.m + ε)).re) ^ 2 ≤
          8 * S.Z ^ 2 * (2 * S.m + S.r) * I2 * y := by
      intro y hy
      let w : ℝ → ℝ := fun ε => y / (Real.pi * (ε ^ 2 + y ^ 2))
      let f : ℝ → ℝ := fun ε => (S.J0_bv (2 * S.m + ε)).re
      have hw_pos : ∀ ε : ℝ, 0 < w ε := fun ε => by dsimp [w]; positivity [Real.pi_pos]
      have hw_cont : Continuous w := by
        dsimp [w]
        exact continuous_const.div (continuous_const.mul (by fun_prop)) (fun ε => by positivity [Real.pi_pos])
      have hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) S.r) volume :=
        hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hJ_bdd : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) S.r)),
          ‖S.J0_bv (2 * S.m + ε)‖ ≤ 16 * S.Z ^ 2 * (2 * S.m + S.r) ∧
          ‖S.J0_bv (2 * S.m + ε)‖ ^ 2 ≤ 16 * S.Z ^ 2 * (2 * S.m + S.r) * (S.J0_bv (2 * S.m + ε)).im := by
        filter_upwards [ae_restrict_of_ae S.hJ0_bv_unitary, ae_restrict_mem measurableSet_Ioo]
          with ε hU hε
        have hM : 0 < 2 * S.m + ε := by linarith [S.hm, hε.1]
        have hualg := lem_6_1_unitarity_algebra S.hZ hM (hU hε)
        refine ⟨le_trans hualg.2.2.2 (by nlinarith [S.hZ, hε.2]), ?_⟩
        have h1 : ‖S.J0_bv (2 * S.m + ε)‖ ^ 2 ≤
            16 * S.Z ^ 2 * (2 * S.m + ε) * (S.J0_bv (2 * S.m + ε)).im := by
          have := (div_le_iff₀ (by positivity [S.hZ] : 0 < 16 * S.Z ^ 2 * (2 * S.m + ε))).mp hualg.1
          linarith
        exact le_trans h1 (by nlinarith [hualg.2.1, sq_pos_of_pos S.hZ, hε.2])
      have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
        have hshift : AEStronglyMeasurable (fun ε : ℝ => S.J0_bv (2 * S.m + ε))
            (volume.restrict (Set.Ioo (0 : ℝ) S.r)) :=
          (S.hJ0_bv_meas.comp_measurePreserving (measurePreserving_add_left volume (2 * S.m))).restrict
        exact Complex.continuous_re.comp_aestronglyMeasurable hshift
      let M_J : ℝ := 16 * S.Z ^ 2 * (2 * S.m + S.r)
      have hM_J : 0 < M_J := by positivity [S.hZ, S.hm, S.hr]
      have hwf_int : IntegrableOn (fun ε => w ε * f ε) (Set.Ioo (0 : ℝ) S.r) volume := by
        have hm0 : AEStronglyMeasurable (fun ε => w ε * f ε) (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
          simpa [Pi.mul_def] using hw_cont.aestronglyMeasurable.mul hf_meas
        refine (hw_int.const_mul M_J).mono' hm0 ?_
        filter_upwards [hJ_bdd] with ε ⟨hJb, _⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos ε)]
        have hf_le : |f ε| ≤ M_J := le_trans (Complex.abs_re_le_norm _) hJb
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf_le (hw_pos ε).le
      have hwf2_int : IntegrableOn (fun ε => w ε * (f ε) ^ 2) (Set.Ioo (0 : ℝ) S.r) volume := by
        have hm0 : AEStronglyMeasurable (fun ε => w ε * (f ε) ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
          simpa [Pi.mul_def, Pi.pow_def] using hw_cont.aestronglyMeasurable.mul (hf_meas.pow 2)
        refine (hw_int.const_mul (M_J ^ 2)).mono' hm0 ?_
        filter_upwards [hJ_bdd] with ε ⟨hJb, _⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos ε), abs_of_nonneg (sq_nonneg _)]
        have hf_le : (f ε) ^ 2 ≤ M_J ^ 2 := by
          have : |f ε| ≤ M_J := le_trans (Complex.abs_re_le_norm _) hJb
          nlinarith [abs_nonneg (f ε), sq_abs (f ε)]
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf_le (hw_pos ε).le
      have hA_val : (∫ ε in Set.Ioo (0 : ℝ) S.r, w ε) = (1 / Real.pi) * Real.arctan (S.r / y) := by
        have hderiv : ∀ ε ∈ Set.uIcc (0 : ℝ) S.r,
            HasDerivAt (fun x : ℝ => (1 / Real.pi) * Real.arctan (x / y)) (w ε) ε := by
          intro ε _
          have h1 : HasDerivAt (fun x : ℝ => x / y) (1 / y) ε := (hasDerivAt_id ε).div_const y
          have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / y)) (1 / (1 + (ε / y) ^ 2) * (1 / y)) ε := by
            simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (ε / y)).comp ε h1
          have h3 := h2.const_mul (1 / Real.pi)
          have hval : 1 / Real.pi * (1 / (1 + (ε / y) ^ 2) * (1 / y)) = w ε := by
            dsimp [w]
            have hd1 : 0 < ε ^ 2 + y ^ 2 := by positivity
            have hd2 : 0 < 1 + (ε / y) ^ 2 := by positivity
            field_simp [Real.pi_ne_zero, hy.ne', hd1.ne', hd2.ne']; ring
          rwa [hval] at h3
        have hint_iv : IntervalIntegrable w volume 0 S.r := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le S.hr.le]; exact hw_int
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
        rw [intervalIntegral.integral_of_le S.hr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
        simpa [zero_div, Real.arctan_zero] using hftc
      have hA_pos : 0 < ∫ ε in Set.Ioo (0 : ℝ) S.r, w ε := by
        rw [hA_val]
        exact mul_pos (by positivity [Real.pi_pos]) (Real.arctan_pos.mpr (div_pos S.hr hy))
      have hA_le : (∫ ε in Set.Ioo (0 : ℝ) S.r, w ε) ≤ 1 / 2 := by
        rw [hA_val]
        have harc := (Real.arctan_lt_pi_div_two (S.r / y)).le
        have := mul_le_mul_of_nonneg_left harc (by positivity [Real.pi_pos] : 0 ≤ 1 / Real.pi)
        have h1 : (1 / Real.pi) * (Real.pi / 2) = 1 / 2 := by field_simp [Real.pi_ne_zero]
        linarith
      set A := ∫ ε in Set.Ioo (0 : ℝ) S.r, w ε
      set B := ∫ ε in Set.Ioo (0 : ℝ) S.r, w ε * f ε
      set C := ∫ ε in Set.Ioo (0 : ℝ) S.r, w ε * (f ε) ^ 2
      have hB2_le_AC : B ^ 2 ≤ A * C := by
        let t : ℝ := B / A
        have hquad_nn : 0 ≤ ∫ ε in Set.Ioo (0 : ℝ) S.r, w ε * (f ε - t) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun ε _ => mul_nonneg (hw_pos ε).le (sq_nonneg _)
        have hquad_eq :
            (∫ ε in Set.Ioo (0 : ℝ) S.r, w ε * (f ε - t) ^ 2) = C - 2 * t * B + t ^ 2 * A := by
          have hexp : ∀ ε : ℝ, w ε * (f ε - t) ^ 2 =
              (w ε * (f ε) ^ 2 - (2 * t) * (w ε * f ε)) + t ^ 2 * w ε := fun ε => by ring
          simp_rw [hexp]
          have hsub_int : IntegrableOn (fun ε => w ε * (f ε) ^ 2 - (2 * t) * (w ε * f ε))
              (Set.Ioo (0 : ℝ) S.r) volume := hwf2_int.sub (hwf_int.const_mul (2 * t))
          rw [integral_add hsub_int (hw_int.const_mul (t ^ 2)),
              integral_sub hwf2_int (hwf_int.const_mul (2 * t)),
              integral_const_mul, integral_const_mul]
        rw [hquad_eq] at hquad_nn
        have hsimp : C - 2 * t * B + t ^ 2 * A = C - B ^ 2 / A := by
          dsimp [t]; field_simp [hA_pos.ne']; ring
        rw [hsimp] at hquad_nn
        have : B ^ 2 / A ≤ C := by linarith
        exact (div_le_iff₀ hA_pos).mp this |>.trans_eq (mul_comm C A)
      have hC_le : C ≤ M_J * I2 * y := by
        have hdom_int : IntegrableOn (fun ε : ℝ => (M_J * y) * (((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε ^ 2))
            (Set.Ioo (0 : ℝ) S.r) volume := hint2.const_mul (M_J * y)
        have hle_int :
            C ≤ ∫ ε in Set.Ioo (0 : ℝ) S.r,
              (M_J * y) * (((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε ^ 2) := by
          apply setIntegral_mono_ae_restrict hwf2_int hdom_int
          filter_upwards [hJ_bdd, ae_restrict_mem measurableSet_Ioo] with ε ⟨_, hJ2⟩ hε
          have hf2_le : (f ε) ^ 2 ≤ ‖S.J0_bv (2 * S.m + ε)‖ ^ 2 := by
            have := Complex.abs_re_le_norm (S.J0_bv (2 * S.m + ε))
            nlinarith [abs_nonneg (f ε), sq_abs (f ε)]
          have hw_le : w ε ≤ y / (Real.pi * ε ^ 2) := by
            dsimp [w]
            apply div_le_div_of_nonneg_left hy.le (by positivity [Real.pi_pos, hε.1])
            nlinarith [Real.pi_pos, sq_nonneg y]
          calc
            w ε * (f ε) ^ 2 ≤ (y / (Real.pi * ε ^ 2)) * (M_J * (S.J0_bv (2 * S.m + ε)).im) :=
              mul_le_mul hw_le (le_trans hf2_le hJ2) (sq_nonneg _) (by positivity [Real.pi_pos, hε.1])
            _ = (M_J * y) * (((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε ^ 2) := by
              field_simp [Real.pi_ne_zero, hε.1.ne']
        rw [integral_const_mul] at hle_int
        simpa [I2, mul_assoc, mul_comm, mul_left_comm] using hle_int
      have hAC : A * C ≤ (1 / 2) * (M_J * I2 * y) :=
        mul_le_mul hA_le hC_le (setIntegral_nonneg measurableSet_Ioo fun ε _ =>
          mul_nonneg (hw_pos ε).le (sq_nonneg _)) (by norm_num)
      have hrew : (1 / 2) * (M_J * I2 * y) = 8 * S.Z ^ 2 * (2 * S.m + S.r) * I2 * y := by
        dsimp [M_J]; ring
      linarith
    have hlhs_lim : Tendsto
        (fun y : ℝ => (∫ ε in Set.Ioo (0 : ℝ) S.r,
          (y / (Real.pi * (ε ^ 2 + y ^ 2))) * (S.J0_bv (2 * S.m + ε)).re) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((-(u0 / 2)) ^ 2)) := hPoisson_right.pow 2
    have hrhs_lim : Tendsto (fun y : ℝ => 8 * S.Z ^ 2 * (2 * S.m + S.r) * I2 * y)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul
        (8 * S.Z ^ 2 * (2 * S.m + S.r) * I2)
    have hle0 : (-(u0 / 2)) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hcs_bound y hy)
    nlinarith [hu0_pos]
  let I2 : ℝ := ∫ ε in Set.Ioo (0 : ℝ) S.r, ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε ^ 2
  have hu_O_tau : ∀ τ : ℝ, 0 < τ → τ < S.r → -S.J0 (2 * S.m - τ) ≤ (I2 + S.C_h) * τ := by
    intro τ hτ0 hτr
    have hrep := (abs_le.mp (hu_rep τ hτ0 hτr)).2
    rw [hu0_zero, zero_add] at hrep
    have hint_k : IntegrableOn
        (fun ε : ℝ => (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ)))
        (Set.Ioo (0 : ℝ) S.r) volume := by
      have hmeas : AEStronglyMeasurable
          (fun ε : ℝ => (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ)))
          (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
        have hshift := (S.hJ0_bv_meas.comp_measurePreserving (measurePreserving_add_left volume (2 * S.m))).restrict (s := Set.Ioo (0 : ℝ) S.r)
        have him := Complex.continuous_im.comp_aestronglyMeasurable hshift
        have hinv : ContinuousOn (fun ε : ℝ => (ε * (ε + τ))⁻¹) (Set.Ioo (0 : ℝ) S.r) :=
          ContinuousOn.inv₀ (by fun_prop) (fun ε hε => (mul_pos hε.1 (by linarith [hε.1])).ne')
        have hinv_m : AEStronglyMeasurable (fun ε : ℝ => (ε * (ε + τ))⁻¹)
            (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := hinv.aestronglyMeasurable measurableSet_Ioo
        have hm0 : AEStronglyMeasurable
            (fun ε : ℝ => (τ / Real.pi * (S.J0_bv (2 * S.m + ε)).im) * (ε * (ε + τ))⁻¹)
            (volume.restrict (Set.Ioo (0 : ℝ) S.r)) := by
          simpa [Pi.mul_def] using (him.const_mul (τ / Real.pi)).mul hinv_m
        refine hm0.congr (Eventually.of_forall fun ε => ?_); ring
      refine hρ_int.mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae S.hJ0_bv_unitary, ae_restrict_mem measurableSet_Ioo]
        with ε hU hε
      have hM : 0 < 2 * S.m + ε := by linarith [S.hm, hε.1]
      have him_nn := (lem_6_1_unitarity_algebra S.hZ hM (hU hε)).2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos, hε.1])]
      have hle : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1])
      calc
        (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ))
            = (τ / (ε + τ)) * (((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε) := by
              rw [div_mul_div_comm, mul_comm (ε + τ) ε]
        _ ≤ 1 * (((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε) :=
          mul_le_mul_of_nonneg_right hle (by positivity [Real.pi_pos, hε.1])
        _ = ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε := one_mul _
    have hint_le :
        (∫ ε in Set.Ioo (0 : ℝ) S.r,
          (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ))) ≤ τ * I2 := by
      rw [← integral_const_mul]
      apply setIntegral_mono_ae_restrict hint_k (hint2.const_mul τ)
      filter_upwards [ae_restrict_of_ae S.hJ0_bv_unitary, ae_restrict_mem measurableSet_Ioo]
        with ε hU hε
      have hM : 0 < 2 * S.m + ε := by linarith [S.hm, hε.1]
      have him_nn := (lem_6_1_unitarity_algebra S.hZ hM (hU hε)).2.1
      have hden : ε ^ 2 ≤ ε * (ε + τ) := by nlinarith [hε.1, hτ0]
      calc
        (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ))
            ≤ (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / ε ^ 2 :=
              div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (sq_pos_of_pos hε.1) hden
        _ = τ * (((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε ^ 2) := by ring
    linarith
  rcases lem_6_2_lower_bound_J0 S with ⟨C_lo, hC_lo, hlow⟩
  have hcontra_lim : Tendsto
      (fun τ : ℝ => (I2 + S.C_h) * τ * (2 * Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) + C_lo))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := (tendsto_tau_mul_log_inv_relKappa S.hm).const_mul (2 * (1 / (16 * Real.pi * S.m * S.Z ^ 2)))
    have h2 := (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul C_lo
    have h3 : Tendsto (fun τ : ℝ => (I2 + S.C_h) * (2 * (1 / (16 * Real.pi * S.m * S.Z ^ 2)) *
        (τ * Real.log (1 / relKappa S.m (2 * S.m - τ))) + C_lo * τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (h1.add h2).const_mul (I2 + S.C_h)
    refine h3.congr fun τ => ?_; unfold Lambda3D; ring
  have hge1 : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      (1 : ℝ) ≤ (I2 + S.C_h) * τ * (2 * Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) + C_lo) := by
    filter_upwards [hlow, Ioo_mem_nhdsGT S.hr] with τ ⟨hdenp, hJge⟩ ⟨hτ0, hτr⟩
    have hJle := hu_O_tau τ hτ0 hτr
    have h1 : (2 * Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) + C_lo)⁻¹ ≤ (I2 + S.C_h) * τ :=
      le_trans hJge hJle
    have h2 := mul_le_mul_of_nonneg_right h1 hdenp.le
    rwa [inv_mul_cancel₀ hdenp.ne'] at h2
  have h1le0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hcontra_lim hge1
  linarith

/-- Step 4d (Positivity of `Im J_0` on an upper half-disk `D_+(r₁)`):
From `lem_6_3_no_zero` (`∫_0^r ρ/ε² = ∞`) and `S.hJ0_spec_rep` + `S.hh_reg_im_bound`, proves
`∃ r₁ ∈ (0, r], ∀ z, ‖z - 2m‖ < r₁ → 0 < z.im → 0 < (S.J0_holo z).im`! -/
theorem lem_6_3b_im_pos_halfdisk (S : Slow3DInputs) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ S.r ∧
      ∀ z : ℂ, ‖z - ((2 * S.m : ℝ) : ℂ)‖ < r₁ → 0 < z.im → 0 < (S.J0_holo z).im := by
  rcases lem_6_2a_spec_integrable S with ⟨hρ_meas, hρ_bdd, hspec_int⟩
  rcases lem_6_2c_spec_to_u_rep S with ⟨hnu0, _, _, _, _, _, _⟩
  have hnozero := lem_6_3_no_zero S
  set ρ : ℝ → ℝ := fun ε => (S.J0_bv (2 * S.m + ε)).im / Real.pi
  -- Claim: `∃ δ ∈ (0, r), 4 * (S.C_h + 1) < ∫ ε in Ioo δ r, ρ ε / ε²`.
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < S.r ∧
      4 * (S.C_h + 1) < ∫ ε in Set.Ioo δ S.r, ρ ε / ε ^ 2 := by
    by_contra hall
    push Not at hall
    -- Contradict `hnozero` by Monotone Convergence on `δ_n = r / (n + 2)`!
    apply hnozero
    set μ := volume.restrict (Set.Ioo (0 : ℝ) S.r)
    have hρ2_meas : AEStronglyMeasurable (fun ε : ℝ => ρ ε / ε ^ 2) μ := by
      have hinv : ContinuousOn (fun ε : ℝ => (ε ^ 2)⁻¹) (Set.Ioo (0 : ℝ) S.r) :=
        ContinuousOn.inv₀ (by fun_prop) (fun ε hε => (sq_pos_of_pos hε.1).ne')
      simpa [div_eq_mul_inv, Pi.mul_def] using hρ_meas.mul (hinv.aestronglyMeasurable measurableSet_Ioo)
    let δ_seq : ℕ → ℝ := fun n => S.r / (n + 2 : ℝ)
    have hδ_pos : ∀ n : ℕ, 0 < δ_seq n := fun n => by dsimp [δ_seq]; positivity [S.hr]
    have hδ_lt : ∀ n : ℕ, δ_seq n < S.r := fun n => by
      dsimp [δ_seq]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 2 : ℝ))]
      have : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      nlinarith [S.hr]
    have hδ_anti : Antitone δ_seq := by
      intro m n hmn
      dsimp [δ_seq]
      apply div_le_div_of_nonneg_left S.hr.le (by positivity)
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    let g_seq : ℕ → ℝ → ENNReal := fun n =>
      Set.indicator (Set.Ioo (δ_seq n) S.r) (fun ε => ENNReal.ofReal (ρ ε / ε ^ 2))
    have hg_meas : ∀ n : ℕ, AEMeasurable (g_seq n) μ := fun n =>
      (hρ2_meas.aemeasurable.ennreal_ofReal).indicator measurableSet_Ioo
    have hg_mono : ∀ᵐ ε : ℝ ∂μ, Monotone (fun n => g_seq n ε) := by
      refine Eventually.of_forall fun ε m n hmn => ?_
      dsimp [g_seq]
      by_cases hmem : ε ∈ Set.Ioo (δ_seq m) S.r
      · have hmem' : ε ∈ Set.Ioo (δ_seq n) S.r := ⟨lt_of_le_of_lt (hδ_anti hmn) hmem.1, hmem.2⟩
        simp [hmem, hmem']
      · simp [hmem]
    have hg_sup : ∀ᵐ ε : ℝ ∂μ, (⨆ n : ℕ, g_seq n ε) = ENNReal.ofReal (ρ ε / ε ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hεr⟩
      apply le_antisymm
      · refine iSup_le fun n => ?_
        dsimp [g_seq]
        by_cases hmem : ε ∈ Set.Ioo (δ_seq n) S.r <;> simp [hmem]
      · have hlim : Tendsto δ_seq atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop h1
        rcases (hlim.eventually (gt_mem_nhds hε0)).exists with ⟨N, hN⟩
        have hmem : ε ∈ Set.Ioo (δ_seq N) S.r := ⟨hN, hεr⟩
        have h1 : ENNReal.ofReal (ρ ε / ε ^ 2) = g_seq N ε := by dsimp [g_seq]; simp [hmem]
        rw [h1]
        exact le_iSup (fun n => g_seq n ε) N
    have hlint_le : (∫⁻ ε, ENNReal.ofReal (ρ ε / ε ^ 2) ∂μ) ≤ ENNReal.ofReal (4 * (S.C_h + 1)) := by
      rw [← lintegral_congr_ae hg_sup, lintegral_iSup' hg_meas hg_mono]
      refine iSup_le fun n => ?_
      have hsub : Set.Ioo (δ_seq n) S.r ⊆ Set.Ioo (0 : ℝ) S.r := Set.Ioo_subset_Ioo_left (hδ_pos n).le
      have hint_n : IntegrableOn (fun ε : ℝ => ρ ε / ε ^ 2) (Set.Ioo (δ_seq n) S.r) volume := by
        set M_ρ : ℝ := 16 * S.Z ^ 2 * (2 * S.m + S.r) / Real.pi
        have hconst : IntegrableOn (fun _ : ℝ => M_ρ / (δ_seq n) ^ 2) (Set.Ioo (δ_seq n) S.r) volume :=
          integrableOn_const (by simp)
        refine hconst.mono' (hρ2_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hρ_bdd,
          ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, hle⟩ hε
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (sq_nonneg _))]
        exact div_le_div₀ (by dsimp [M_ρ]; positivity [S.hZ, S.hm, S.hr, Real.pi_pos]) hle
          (sq_pos_of_pos (hδ_pos n)) (pow_le_pow_left₀ (hδ_pos n).le hε.1.le 2)
      have hnn_n : 0 ≤ᵐ[volume.restrict (Set.Ioo (δ_seq n) S.r)] (fun ε => ρ ε / ε ^ 2) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hρ_bdd] with ε ⟨hnn, _⟩
        exact div_nonneg hnn (sq_nonneg _)
      have hl_eq : (∫⁻ ε, g_seq n ε ∂μ) =
          ∫⁻ ε in Set.Ioo (δ_seq n) S.r, ENNReal.ofReal (ρ ε / ε ^ 2) := by
        dsimp [g_seq, μ]
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr hsub]
      rw [hl_eq, ← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
      exact ENNReal.ofReal_le_ofReal (hall (δ_seq n) (hδ_pos n) (hδ_lt n))
    have hfin : HasFiniteIntegral (fun ε : ℝ => ρ ε / ε ^ 2) μ := by
      unfold HasFiniteIntegral
      have hcongr : (∫⁻ ε, ‖ρ ε / ε ^ 2‖ₑ ∂μ) = ∫⁻ ε, ENNReal.ofReal (ρ ε / ε ^ 2) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hρ_bdd] with ε ⟨hnn, _⟩
        exact Real.eNorm_eq_ofReal (div_nonneg hnn (sq_nonneg _))
      rw [hcongr]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    exact ⟨hρ2_meas, hfin⟩
  rcases hδ_ex with ⟨δ, hδ0, hδr, hδ_big⟩
  let δ' : ℝ := min δ (S.r / 2)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by linarith [S.hr])
  have hδ'le : δ' ≤ S.r := le_trans (min_le_right _ _) (by linarith [S.hr])
  refine ⟨δ', hδ'0, hδ'le, ?_⟩
  intro z hz_ball' hzim
  have hz_ball : ‖z - ((2 * S.m : ℝ) : ℂ)‖ < δ := lt_of_lt_of_le hz_ball' (min_le_left _ _)
  have hz_r2 : ‖z - ((2 * S.m : ℝ) : ℂ)‖ < S.r / 2 := lt_of_lt_of_le hz_ball' (min_le_right _ _)
  have hz_r : ‖z - ((2 * S.m : ℝ) : ℂ)‖ < S.r := lt_trans hz_ball hδr
  have hint_c := hspec_int z (Or.inl hzim)
  have hspec := S.hJ0_spec_rep z hz_r (Or.inl hzim.ne')
  rw [hnu0, Complex.ofReal_zero, zero_div, add_zero] at hspec
  have him_eq := congr_arg Complex.im hspec
  have hpt_im : ∀ ε : ℝ,
      (((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z)).im) =
        ρ ε * z.im / ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2 := by
    intro ε
    rw [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub,
        Complex.normSq_eq_norm_sq]
    have hsub_im : ((((2 * S.m + ε : ℝ) : ℂ)) - z).im = -z.im := by simp
    rw [hsub_im]; ring
  have him_comm : (∫ ε in Set.Ioo (0 : ℝ) S.r,
      ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).im =
      ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε * z.im / ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2 := by
    have h1 := (Complex.imCLM.integral_comp_comm hint_c).symm
    rw [show (∫ ε in Set.Ioo (0 : ℝ) S.r, ((ρ ε : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z))).im =
        Complex.imCLM (∫ ε in Set.Ioo (0 : ℝ) S.r,
          (((S.J0_bv (2 * S.m + ε)).im / Real.pi : ℝ) : ℂ) / ((((2 * S.m + ε : ℝ) : ℂ)) - z)) from rfl,
        h1]
    exact integral_congr_ae (Eventually.of_forall hpt_im)
  have him_int : IntegrableOn (fun ε : ℝ => ρ ε * z.im / ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2)
      (Set.Ioo (0 : ℝ) S.r) volume :=
    (Complex.imCLM.integrable_comp hint_c).congr (Eventually.of_forall hpt_im)
  have hsub : Set.Ioo δ S.r ⊆ Set.Ioo (0 : ℝ) S.r := Set.Ioo_subset_Ioo_left hδ0.le
  have hint_δ : IntegrableOn (fun ε : ℝ => ρ ε / ε ^ 2) (Set.Ioo δ S.r) volume := by
    set M_ρ : ℝ := 16 * S.Z ^ 2 * (2 * S.m + S.r) / Real.pi
    have hρ2_meas : AEStronglyMeasurable (fun ε : ℝ => ρ ε / ε ^ 2) (volume.restrict (Set.Ioo δ S.r)) := by
      have hinv : ContinuousOn (fun ε : ℝ => (ε ^ 2)⁻¹) (Set.Ioo δ S.r) :=
        ContinuousOn.inv₀ (by fun_prop) (fun ε hε => (sq_pos_of_pos (lt_trans hδ0 hε.1)).ne')
      simpa [div_eq_mul_inv, Pi.mul_def] using
        (hρ_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).mul
          (hinv.aestronglyMeasurable measurableSet_Ioo)
    have hconst : IntegrableOn (fun _ : ℝ => M_ρ / δ ^ 2) (Set.Ioo δ S.r) volume :=
      integrableOn_const (by simp)
    refine hconst.mono' hρ2_meas ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hρ_bdd,
      ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, hle⟩ hε
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (sq_nonneg _))]
    exact div_le_div₀ (by dsimp [M_ρ]; positivity [S.hZ, S.hm, S.hr, Real.pi_pos]) hle
      (sq_pos_of_pos hδ0) (pow_le_pow_left₀ hδ0.le hε.1.le 2)
  have hstep1 :
      (∫ ε in Set.Ioo δ S.r, (z.im / 4) * (ρ ε / ε ^ 2)) ≤
        ∫ ε in Set.Ioo δ S.r, ρ ε * z.im / ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2 := by
    apply setIntegral_mono_ae_restrict (hint_δ.const_mul (z.im / 4)) (him_int.mono_set hsub)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hρ_bdd,
      ae_restrict_mem measurableSet_Ioo] with ε ⟨hnn, _⟩ hε
    have hε0 : 0 < ε := lt_trans hδ0 hε.1
    have hnorm_le : ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ≤ 2 * ε := by
      have hrew : (((2 * S.m + ε : ℝ) : ℂ)) - z = (ε : ℂ) - (z - ((2 * S.m : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hrew]
      have h1 := norm_sub_le (ε : ℂ) (z - ((2 * S.m : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0] at h1
      linarith [hε.1, hz_ball]
    have hnorm_pos : 0 < ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ := by
      have h1 := Complex.abs_im_le_norm ((((2 * S.m + ε : ℝ) : ℂ)) - z)
      have h2 : ((((2 * S.m + ε : ℝ) : ℂ)) - z).im = -z.im := by simp
      rw [h2, abs_neg, abs_of_pos hzim] at h1; linarith
    have hsq_le : ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2 ≤ 4 * ε ^ 2 := by
      have := pow_le_pow_left₀ hnorm_pos.le hnorm_le 2; nlinarith
    have hdiv_le : (ρ ε * z.im) / (4 * ε ^ 2) ≤ (ρ ε * z.im) / ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hnn hzim.le) (sq_pos_of_pos hnorm_pos) hsq_le
    have hrew2 : (z.im / 4) * (ρ ε / ε ^ 2) = (ρ ε * z.im) / (4 * ε ^ 2) := by ring
    linarith
  have hstep2 :
      (∫ ε in Set.Ioo δ S.r, ρ ε * z.im / ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2) ≤
        ∫ ε in Set.Ioo (0 : ℝ) S.r, ρ ε * z.im / ‖(((2 * S.m + ε : ℝ) : ℂ)) - z‖ ^ 2 := by
    apply setIntegral_mono_set him_int
    · filter_upwards [hρ_bdd] with ε ⟨hnn, _⟩
      exact div_nonneg (mul_nonneg hnn hzim.le) (sq_nonneg _)
    · exact Eventually.of_forall hsub
  rw [integral_const_mul] at hstep1
  have hreg_lb := (abs_le.mp (S.hh_reg_im_bound z hz_r2 hzim)).1
  rw [him_eq, Complex.add_im, him_comm]
  have hbig : (S.C_h + 1) * z.im < (z.im / 4) * ∫ ε in Set.Ioo δ S.r, ρ ε / ε ^ 2 := by
    nlinarith [hzim]
  linarith

/-- Step 4 (Upper bound) of Proposition 6.1, Eq. (6.9b):
Combining `lem_6_1_unitarity_algebra`, `lem_6_2b_pos_neighborhood`, `lem_6_2c_spec_to_u_rep`,
`lem_6_3_no_zero`, `lem_6_3b_im_pos_halfdisk`, `S.hLusinPrivalov`, `S.hHerglotz`, and
`herglotz_1d_integral_exact` proves (with ZERO extra hypotheses beyond `S : Slow3DInputs`):
(1) `∃ C_hi ≥ 0, ∀ᶠ τ in 𝓝[>] 0, 0 < Lambda3D m Z κ - C_hi ∧ -J_0(2m - τ) ≤ (Lambda3D m Z κ - C_hi)⁻¹`,
(2) `Tendsto S.J0 (𝓝[<] (2 * S.m)) (𝓝 0)`,
(3) `∃ c > 0, ∀ᶠ z in 𝓝[<] (2 * S.m), c * relKappa S.m z ≤ -S.J0 z`. -/
theorem lem_6_4_upper_bound_J0 (S : Slow3DInputs) :
    (∃ C_hi : ℝ, 0 ≤ C_hi ∧
      ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
        let κ := relKappa S.m (2 * S.m - τ)
        0 < Lambda3D S.m S.Z κ - C_hi ∧
        -S.J0 (2 * S.m - τ) ≤ (Lambda3D S.m S.Z κ - C_hi)⁻¹) ∧
    Tendsto S.J0 (𝓝[<] (2 * S.m)) (𝓝 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * S.m), c * relKappa S.m z ≤ -S.J0 z) := by
  rcases lem_6_2b_pos_neighborhood S with ⟨r₀, hr₀, hr₀_le, hpos_r₀⟩
  rcases lem_6_3b_im_pos_halfdisk S with ⟨r₁_im, hr₁_im, hr₁_im_le, him_pos⟩
  let r₁ : ℝ := min r₀ r₁_im
  have hr₁ : 0 < r₁ := lt_min hr₀ hr₁_im
  have hr₁_le : r₁ ≤ S.r := le_trans (min_le_left _ _) hr₀_le
  have him_r₁ : ∀ z : ℂ, ‖z - ((2 * S.m : ℝ) : ℂ)‖ < r₁ → 0 < z.im → 0 < (S.J0_holo z).im :=
    fun z hz hzim => him_pos z (lt_of_lt_of_le hz (min_le_right _ _)) hzim
  have hpos_r₁ : ∀ τ : ℝ, 0 < τ → τ < r₁ → 0 < -(S.J0_holo ((2 * S.m - τ : ℝ) : ℂ)).re :=
    fun τ hτ0 hτ1 => hpos_r₀ τ hτ0 (lt_of_lt_of_le hτ1 (min_le_left _ _))
  rcases S.hHerglotz r₁ hr₁ hr₁_le him_r₁ hpos_r₁ with ⟨C_H, hC_H, hHerg⟩
  have hJ0_bv_ae_ne_r1 : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) r₁)), S.J0_bv (2 * S.m + ε) ≠ 0 := by
    apply S.hLusinPrivalov r₁ hr₁ hr₁_le
    refine ⟨r₁ / 2, by linarith, by linarith, ?_⟩
    have hpos := hpos_r₁ (r₁ / 2) (by linarith) (by linarith)
    linarith
  let r' : ℝ := r₁ / 2
  have hr' : 0 < r' := by dsimp [r']; linarith
  have hr'_le : r' ≤ S.r := by dsimp [r']; linarith
  have hJ0_bv_ae_ne : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) r')), S.J0_bv (2 * S.m + ε) ≠ 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (by dsimp [r']; linarith)) hJ0_bv_ae_ne_r1
  have hpos_r' : ∀ τ : ℝ, 0 < τ → τ < r' → 0 < -S.J0 (2 * S.m - τ) :=
    fun τ hτ0 hτr' => hpos_r₁ τ hτ0 (by dsimp [r'] at hτr'; linarith)
  -- Step A: Lower bound `1 / (-J0(2m - τ)) ≥ Lambda3D m Z κ - C_hi` for small `τ > 0`.
  let K_r' : ℝ := r' * (2 * S.m) / (2 * S.m + r')
  have hK_r' : 0 < K_r' := by dsimp [K_r']; positivity [hr', S.hm]
  let C_hi : ℝ :=
    C_H +
    (1 / (32 * Real.pi * S.m * S.Z ^ 2)) *
      (|Real.log K_r'| + |Real.log (4 / (3 * S.m))| + |Real.log (1 / S.m)|) + 1
  have hC_hi : 0 ≤ C_hi := by positivity [hC_H, S.hm, S.hZ, Real.pi_pos]
  have hlog_top : Tendsto (fun τ : ℝ => Real.log (1 / relKappa S.m (2 * S.m - τ)))
      (𝓝[>] (0 : ℝ)) atTop := by
    have hκ0 : Tendsto (fun τ : ℝ => relKappa S.m (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · unfold relKappa
        have hc : Continuous (fun τ : ℝ => Real.sqrt (S.m ^ 2 - (2 * S.m - τ) ^ 2 / 4)) := by fun_prop
        have hv : Real.sqrt (S.m ^ 2 - (2 * S.m - 0) ^ 2 / 4) = 0 := by
          have : S.m ^ 2 - (2 * S.m - 0) ^ 2 / 4 = 0 := by ring
          rw [this, Real.sqrt_zero]
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hv] at h0
      · filter_upwards [Ioo_mem_nhdsGT S.hm] with τ ⟨hτ0, hτm⟩
        exact Real.sqrt_pos.mpr (by nlinarith)
    have hinv : Tendsto (fun τ : ℝ => (1 : ℝ) / relKappa S.m (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hκ0
    exact Real.tendsto_log_atTop.comp hinv
  have hLam_top : Tendsto (fun τ : ℝ => Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)))
      (𝓝[>] (0 : ℝ)) atTop :=
    hlog_top.const_mul_atTop (by positivity [S.hm, S.hZ, Real.pi_pos])
  have hupper_ev : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      let κ := relKappa S.m (2 * S.m - τ)
      0 < Lambda3D S.m S.Z κ - C_hi ∧
      -S.J0 (2 * S.m - τ) ≤ (Lambda3D S.m S.Z κ - C_hi)⁻¹ := by
    have hbig : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), C_hi < Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) :=
      hLam_top.eventually (eventually_gt_atTop C_hi)
    have hsmall : Set.Ioo (0 : ℝ) (min r' (min (S.m / 2) (min K_r' 1))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hr' (lt_min (by linarith [S.hm]) (lt_min hK_r' zero_lt_one)))
    filter_upwards [hbig, hsmall] with τ hLam_gt ⟨hτ0, hτmin⟩
    dsimp only
    have hτr' : τ < r' := lt_of_lt_of_le hτmin (min_le_left _ _)
    have hτm2 : τ < S.m / 2 := lt_of_lt_of_le hτmin (le_trans (min_le_right _ _) (min_le_left _ _))
    have hτK : τ < K_r' := lt_of_lt_of_le hτmin
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hτ2m : τ < 2 * S.m := by linarith [S.hm]
    have hsub_pos : 0 < Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) - C_hi := sub_pos.mpr hLam_gt
    refine ⟨hsub_pos, ?_⟩
    -- Apply `hHerg` and compare integrand pointwise using unitarity!
    have hHτ := (hHerg τ hτ0 hτr').2
    have hHintτ := (hHerg τ hτ0 hτr').1
    have hint_lb : IntegrableOn
        (fun ε : ℝ => (1 / (16 * S.Z ^ 2)) * (1 / ((2 * S.m + ε) * (ε + τ))))
        (Set.Ioo (0 : ℝ) r') volume := by
      have hc : ContinuousOn
          (fun ε : ℝ => (1 / (16 * S.Z ^ 2)) * (1 / ((2 * S.m + ε) * (ε + τ))))
          (Set.Icc 0 r') :=
        continuousOn_const.mul (ContinuousOn.div continuousOn_const (by fun_prop)
          (fun ε hε => (mul_pos (by linarith [S.hm, hε.1]) (by linarith [hε.1])).ne'))
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_ge :
        (∫ ε in Set.Ioo (0 : ℝ) r', (1 / (16 * S.Z ^ 2)) * (1 / ((2 * S.m + ε) * (ε + τ)))) ≤
          ∫ ε in Set.Ioo (0 : ℝ) r',
            ((S.J0_bv (2 * S.m + ε)).im / ‖S.J0_bv (2 * S.m + ε)‖ ^ 2) / (ε + τ) := by
      apply setIntegral_mono_ae_restrict hint_lb hHintτ
      have hU_r' : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) r')),
          ε ∈ Set.Ioo (0 : ℝ) S.r →
            ‖1 + Complex.I * S.J0_bv (2 * S.m + ε) / ((8 * S.Z ^ 2 * (2 * S.m + ε) : ℝ) : ℂ)‖ ≤ 1 :=
        ae_restrict_of_ae S.hJ0_bv_unitary
      filter_upwards [hU_r', hJ0_bv_ae_ne, ae_restrict_mem measurableSet_Ioo] with ε hU hne hε
      have hε_r : ε ∈ Set.Ioo (0 : ℝ) S.r := ⟨hε.1, lt_of_lt_of_le hε.2 hr'_le⟩
      have hM : 0 < 2 * S.m + ε := by linarith [S.hm, hε.1]
      have hualg := lem_6_1_unitarity_algebra S.hZ hM (hU hε_r)
      have hnorm_pos : 0 < ‖S.J0_bv (2 * S.m + ε)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hinv_le : 1 / (16 * S.Z ^ 2 * (2 * S.m + ε)) ≤
          (S.J0_bv (2 * S.m + ε)).im / ‖S.J0_bv (2 * S.m + ε)‖ ^ 2 := by
        rw [le_div_iff₀ hnorm_pos]
        have hrew : 1 / (16 * S.Z ^ 2 * (2 * S.m + ε)) * ‖S.J0_bv (2 * S.m + ε)‖ ^ 2 =
            ‖S.J0_bv (2 * S.m + ε)‖ ^ 2 / (16 * S.Z ^ 2 * (2 * S.m + ε)) := by ring
        rw [hrew]; exact hualg.1
      have h1 : (1 / (16 * S.Z ^ 2)) * (1 / ((2 * S.m + ε) * (ε + τ))) =
          (1 / (16 * S.Z ^ 2 * (2 * S.m + ε))) / (ε + τ) := by
        rw [div_mul_div_comm, one_mul, div_div]; congr 1; ring
      rw [h1]
      exact div_le_div_of_nonneg_right hinv_le (by linarith [hε.1])
    rw [integral_const_mul, herglotz_1d_integral_exact S.hm hr' hτ0 hτ2m] at hint_ge
    have hlog_ge : Real.log (K_r' / τ) ≤ Real.log (((r' + τ) * (2 * S.m)) / (τ * (2 * S.m + r'))) := by
      apply Real.log_le_log (by positivity)
      dsimp [K_r']
      rw [div_div, div_le_div_iff₀ (by positivity [S.hm, hr']) (by positivity [S.hm, hr'])]
      have hfac : 0 < 2 * S.m * (τ * (2 * S.m + r')) := by positivity [S.hm, hr']
      nlinarith [hτ0]
    have hlog_nn : 0 ≤ Real.log (K_r' / τ) := Real.log_nonneg ((one_le_div hτ0).mpr hτK.le)
    have hinv_2m : 1 / (2 * S.m) ≤ 1 / (2 * S.m - τ) :=
      div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    have hprod_lb :
        (1 / (32 * Real.pi * S.m * S.Z ^ 2)) * Real.log (K_r' / τ) ≤
          (1 / Real.pi) *
            ((1 / (16 * S.Z ^ 2)) *
              ((1 / (2 * S.m - τ)) * Real.log (((r' + τ) * (2 * S.m)) / (τ * (2 * S.m + r'))))) := by
      have h1 : (1 / (2 * S.m)) * Real.log (K_r' / τ) ≤
          (1 / (2 * S.m - τ)) * Real.log (((r' + τ) * (2 * S.m)) / (τ * (2 * S.m + r'))) :=
        mul_le_mul hinv_2m hlog_ge hlog_nn (by positivity [S.hm])
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity [Real.pi_pos, S.hZ] : 0 ≤ (1 / Real.pi) * (1 / (16 * S.Z ^ 2)))
      have hrew : (1 / Real.pi) * (1 / (16 * S.Z ^ 2)) * ((1 / (2 * S.m)) * Real.log (K_r' / τ)) =
          (1 / (32 * Real.pi * S.m * S.Z ^ 2)) * Real.log (K_r' / τ) := by ring
      linarith
    -- Relate `log(K_r' / τ)` to `2 * log(1 / κ)`:
    set κ := relKappa S.m (2 * S.m - τ)
    have hκp : 0 < κ := Real.sqrt_pos.mpr (by nlinarith [S.hm])
    have hκsq : κ ^ 2 = τ * (4 * S.m - τ) / 4 := by
      dsimp [κ, relKappa]; rw [Real.sq_sqrt (by nlinarith [S.hm])]; ring
    have hlog_rel :
        2 * Real.log (1 / κ) - (|Real.log K_r'| + |Real.log (4 / (3 * S.m))| + |Real.log (1 / S.m)|) ≤
          Real.log (K_r' / τ) := by
      have h2k : 2 * Real.log (1 / κ) = Real.log (1 / τ) + Real.log (4 / (4 * S.m - τ)) := by
        have h1 : 2 * Real.log (1 / κ) = Real.log (1 / κ ^ 2) := by
          rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
        have h4m_pos : 0 < 4 * S.m - τ := by linarith [S.hm]
        have h2 : 1 / κ ^ 2 = (1 / τ) * (4 / (4 * S.m - τ)) := by
          rw [hκsq]; field_simp [hτ0.ne', h4m_pos.ne']
        rw [h1, h2, Real.log_mul (by positivity) (by positivity)]
      have hK_split : Real.log (K_r' / τ) = Real.log K_r' + Real.log (1 / τ) := by
        rw [div_eq_mul_inv, Real.log_mul hK_r'.ne' (inv_ne_zero hτ0.ne'), one_div]
      have h4m_ub : Real.log (4 / (4 * S.m - τ)) ≤ Real.log (4 / (3 * S.m)) := by
        apply Real.log_le_log (by positivity [show 0 < 4 * S.m - τ by linarith [S.hm]])
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity [S.hm])
        linarith [S.hm]
      have habs1 : -|Real.log K_r'| ≤ Real.log K_r' := neg_abs_le _
      have habs2 : Real.log (4 / (3 * S.m)) ≤ |Real.log (4 / (3 * S.m))| := le_abs_self _
      have habs3 : 0 ≤ |Real.log (1 / S.m)| := abs_nonneg _
      linarith
    have hinv_ge : Lambda3D S.m S.Z κ - C_hi ≤ 1 / (-S.J0 (2 * S.m - τ)) := by
      have h1 : (1 / Real.pi) *
          ((1 / (16 * S.Z ^ 2)) *
            ((1 / (2 * S.m - τ)) * Real.log (((r' + τ) * (2 * S.m)) / (τ * (2 * S.m + r'))))) - C_H ≤
          1 / (-S.J0 (2 * S.m - τ)) := by
        have hmul := mul_le_mul_of_nonneg_left hint_ge (by positivity [Real.pi_pos] : 0 ≤ 1 / Real.pi)
        exact le_trans (sub_le_sub_right hmul C_H) hHτ
      have h2 : Lambda3D S.m S.Z κ - C_hi ≤
          (1 / (32 * Real.pi * S.m * S.Z ^ 2)) * Real.log (K_r' / τ) - C_H := by
        unfold Lambda3D; dsimp [C_hi]
        have hcoef : 0 < 1 / (32 * Real.pi * S.m * S.Z ^ 2) := by positivity [S.hm, S.hZ, Real.pi_pos]
        have hmul := mul_le_mul_of_nonneg_left hlog_rel hcoef.le
        have hrew : (1 / (32 * Real.pi * S.m * S.Z ^ 2)) * (2 * Real.log (1 / κ)) =
            (1 / (16 * Real.pi * S.m * S.Z ^ 2)) * Real.log (1 / κ) := by ring
        linarith
      linarith
    have hupos : 0 < -S.J0 (2 * S.m - τ) := hpos_r' τ hτ0 hτr'
    have hinv_le := inv_anti₀ hsub_pos hinv_ge
    rwa [one_div, inv_inv] at hinv_le
  -- Step B: Deduce `J0(z) → 0` as `z ↑ 2m`!
  have hu_tendsto_zero : Tendsto (fun τ : ℝ => -S.J0 (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrhs : Tendsto (fun τ : ℝ => (Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) - C_hi)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hLam_top.atTop_add tendsto_const_nhds)
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [Ioo_mem_nhdsGT hr'] with τ ⟨hτ0, hτr'⟩
      exact (hpos_r' τ hτ0 hτr').le
    · filter_upwards [hupper_ev] with τ hτ
      exact hτ.2
  have hJ0_tendsto : Tendsto S.J0 (𝓝[<] (2 * S.m)) (𝓝 0) := by
    have hmap : Tendsto (fun z : ℝ => 2 * S.m - z) (𝓝[<] (2 * S.m)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun z : ℝ => 2 * S.m - z) (𝓝[<] (2 * S.m)) (𝓝 (2 * S.m - 2 * S.m)) :=
          tendsto_const_nhds.sub nhdsWithin_le_nhds
        simpa using h1
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact sub_pos.mpr hz
    have hneg := (hu_tendsto_zero.comp hmap).neg
    have hrew : (fun z : ℝ => -(-S.J0 (2 * S.m - (2 * S.m - z)))) = S.J0 := by
      ext z; simp
    simpa [Function.comp_def, hrew] using hneg
  -- Step C: From `lem_6_2_lower_bound_J0`, deduce `-S.J0 z ≥ 1 * relKappa S.m z` eventually!
  have hJ0_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * S.m), c * relKappa S.m z ≤ -S.J0 z := by
    rcases lem_6_2_lower_bound_J0 S with ⟨C_lo, hC_lo, hlow⟩
    refine ⟨1, zero_lt_one, ?_⟩
    have hmap : Tendsto (fun z : ℝ => 2 * S.m - z) (𝓝[<] (2 * S.m)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun z : ℝ => 2 * S.m - z) (𝓝[<] (2 * S.m)) (𝓝 (2 * S.m - 2 * S.m)) :=
          tendsto_const_nhds.sub nhdsWithin_le_nhds
        simpa using h1
      · filter_upwards [self_mem_nhdsWithin] with z hz; exact sub_pos.mpr hz
    have hκ_zero : Tendsto (fun z : ℝ => relKappa S.m z) (𝓝[<] (2 * S.m)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · unfold relKappa
        have hc : Continuous (fun z : ℝ => Real.sqrt (S.m ^ 2 - z ^ 2 / 4)) := by fun_prop
        have hv : Real.sqrt (S.m ^ 2 - (2 * S.m) ^ 2 / 4) = 0 := by
          have : S.m ^ 2 - (2 * S.m) ^ 2 / 4 = 0 := by ring
          rw [this, Real.sqrt_zero]
        rw [← hv]; exact (hc.tendsto (2 * S.m)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hm] : (0 : ℝ) < 2 * S.m)] with z ⟨hz0, hz2⟩
        exact Real.sqrt_pos.mpr (by nlinarith)
    have hκ_prod : Tendsto (fun z : ℝ => relKappa S.m z * (2 * Lambda3D S.m S.Z (relKappa S.m z) + C_lo))
        (𝓝[<] (2 * S.m)) (𝓝 0) := by
      have h1 := tendsto_mul_log_inv_zero.comp hκ_zero
      have h2 : Tendsto (fun z : ℝ => relKappa S.m z) (𝓝[<] (2 * S.m)) (𝓝 0) :=
        hκ_zero.mono_right nhdsWithin_le_nhds
      have h3 : Tendsto (fun z : ℝ => (1 / (8 * Real.pi * S.m * S.Z ^ 2)) *
          (relKappa S.m z * Real.log (1 / relKappa S.m z)) + C_lo * relKappa S.m z)
          (𝓝[<] (2 * S.m)) (𝓝 0) := by
        have h := (h1.const_mul (1 / (8 * Real.pi * S.m * S.Z ^ 2))).add (h2.const_mul C_lo)
        rw [mul_zero, mul_zero, add_zero] at h
        exact h
      refine h3.congr fun z => ?_; unfold Lambda3D; ring
    filter_upwards [hmap.eventually hlow, hκ_prod.eventually (ge_mem_nhds zero_lt_one)] with z ⟨hdp, hJge⟩ hkle1
    have hz_rew : 2 * S.m - (2 * S.m - z) = z := by ring
    rw [hz_rew] at hdp hJge
    rw [one_mul]
    have hle_inv : relKappa S.m z ≤ (2 * Lambda3D S.m S.Z (relKappa S.m z) + C_lo)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hkle1 (inv_pos.mpr hdp).le
      rwa [mul_inv_cancel_right₀ hdp.ne', one_mul] at h1
    exact le_trans hle_inv hJge
  exact ⟨⟨C_hi, hC_hi, hupper_ev⟩, hJ0_tendsto, hJ0_lower⟩

/-- Step 5 (Tauberian kernel inequalities & limit transfer) of Proposition 6.1 & Theorem 7.1(i):
PURE REAL ANALYSIS (ZERO QFT assumptions)!
For `ρ ≥ 0` a.e. on `(0, r)` with `∫_0^r ρ(ε)/ε dε < ∞` and
`|u τ - ∫_0^r τ ρ(ε)/(ε(ε+τ)) dε| ≤ C_u τ`, putting `N(t) = ∫_0^t ρ(ε)/ε dε`:
(1) Upper transfer: if `∀ᶠ τ in 𝓝[>] 0, log(1/τ) * u τ ≤ B` (`0 ≤ B`), then
    `∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, log(1/t) * N t ≤ B + ε`.
(2) Lower transfer: if `∀ᶠ τ in 𝓝[>] 0, A ≤ log(1/τ) * u τ` (`0 ≤ A`), then
    `∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, A - ε ≤ log(1/t) * N t`. -/
theorem lem_6_5_tauberian {ρ u : ℝ → ℝ} {r C_u : ℝ} (hr : 0 < r) (_hC_u : 0 ≤ C_u)
    (hρ_nn : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) r)), 0 ≤ ρ ε)
    (hρ_int : IntegrableOn (fun ε : ℝ => ρ ε / ε) (Set.Ioo (0 : ℝ) r) volume)
    (hu_rep : ∀ τ : ℝ, 0 < τ → τ < r →
      |u τ - ∫ ε in Set.Ioo (0 : ℝ) r, (τ * ρ ε) / (ε * (ε + τ))| ≤ C_u * τ) :
    let N : ℝ → ℝ := fun t => ∫ ε in Set.Ioo (0 : ℝ) t, ρ ε / ε
    (∀ B : ℝ, 0 ≤ B →
      (∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), Real.log (1 / τ) * u τ ≤ B) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), Real.log (1 / t) * N t ≤ B + ε) ∧
    (∀ A : ℝ, 0 ≤ A →
      (∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), A ≤ Real.log (1 / τ) * u τ) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), A - ε ≤ Real.log (1 / t) * N t) := by
  dsimp only
  set N : ℝ → ℝ := fun t => ∫ ε in Set.Ioo (0 : ℝ) t, ρ ε / ε
  -- Helper: integrability of the kernel integrand on `(0, r)`.
  have hkern_int : ∀ τ : ℝ, 0 < τ →
      IntegrableOn (fun ε : ℝ => (τ * ρ ε) / (ε * (ε + τ))) (Set.Ioo (0 : ℝ) r) volume := by
    intro τ hτ
    have hinv : ContinuousOn (fun ε : ℝ => τ / (ε + τ)) (Set.Ioo (0 : ℝ) r) :=
      continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1])
    have hmeas : AEStronglyMeasurable (fun ε : ℝ => (τ * ρ ε) / (ε * (ε + τ)))
        (volume.restrict (Set.Ioo (0 : ℝ) r)) := by
      have hm0 : AEStronglyMeasurable (fun ε : ℝ => (τ / (ε + τ)) * (ρ ε / ε))
          (volume.restrict (Set.Ioo (0 : ℝ) r)) := by
        simpa [Pi.mul_def] using (hinv.aestronglyMeasurable measurableSet_Ioo).mul hρ_int.aestronglyMeasurable
      refine hm0.congr (Eventually.of_forall fun ε => ?_)
      dsimp only
      rw [div_mul_div_comm, mul_comm (ε + τ) ε]
    refine hρ_int.mono' hmeas ?_
    filter_upwards [hρ_nn, ae_restrict_mem measurableSet_Ioo] with ε hnn hε
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hε.1])]
    have hle : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1])
    calc
      (τ * ρ ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (ρ ε / ε) := by
        rw [div_mul_div_comm, mul_comm (ε + τ) ε]
      _ ≤ 1 * (ρ ε / ε) := mul_le_mul_of_nonneg_right hle (div_nonneg hnn hε.1.le)
      _ = ρ ε / ε := one_mul _
  -- Kernel inequality 1: `N (θ * τ) ≤ (1 + θ) * (u τ + C_u * τ)` for `0 < θ < 1`, `0 < τ < r`.
  have hker1 : ∀ θ τ : ℝ, 0 < θ → θ < 1 → 0 < τ → τ < r →
      N (θ * τ) ≤ (1 + θ) * (u τ + C_u * τ) := by
    intro θ τ hθ0 hθ1 hτ0 hτr
    have hθτ_le : θ * τ ≤ r := by nlinarith
    have hrep := (abs_le.mp (hu_rep τ hτ0 hτr)).1
    have hsub_le :
        (∫ ε in Set.Ioo (0 : ℝ) (θ * τ), (1 / (1 + θ)) * (ρ ε / ε)) ≤
          ∫ ε in Set.Ioo (0 : ℝ) r, (τ * ρ ε) / (ε * (ε + τ)) := by
      have hstep1 :
          (∫ ε in Set.Ioo (0 : ℝ) (θ * τ), (1 / (1 + θ)) * (ρ ε / ε)) ≤
            ∫ ε in Set.Ioo (0 : ℝ) (θ * τ), (τ * ρ ε) / (ε * (ε + τ)) := by
        apply setIntegral_mono_ae_restrict
          ((hρ_int.mono_set (Set.Ioo_subset_Ioo_right hθτ_le)).const_mul (1 / (1 + θ)))
          ((hkern_int τ hτ0).mono_set (Set.Ioo_subset_Ioo_right hθτ_le))
        have hρ_sub : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) (θ * τ))), 0 ≤ ρ ε :=
          ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hθτ_le) hρ_nn
        filter_upwards [hρ_sub, ae_restrict_mem measurableSet_Ioo] with ε hnn hε
        have hfrac : 1 / (1 + θ) ≤ τ / (ε + τ) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith [hε.1])]
          nlinarith [hε.2]
        calc
          (1 / (1 + θ)) * (ρ ε / ε) ≤ (τ / (ε + τ)) * (ρ ε / ε) :=
            mul_le_mul_of_nonneg_right hfrac (div_nonneg hnn hε.1.le)
          _ = (τ * ρ ε) / (ε * (ε + τ)) := by rw [div_mul_div_comm, mul_comm (ε + τ) ε]
      have hstep2 :
          (∫ ε in Set.Ioo (0 : ℝ) (θ * τ), (τ * ρ ε) / (ε * (ε + τ))) ≤
            ∫ ε in Set.Ioo (0 : ℝ) r, (τ * ρ ε) / (ε * (ε + τ)) := by
        apply setIntegral_mono_set (hkern_int τ hτ0)
        · filter_upwards [hρ_nn, ae_restrict_mem measurableSet_Ioo] with ε hnn hε
          positivity [hε.1]
        · exact Eventually.of_forall (Set.Ioo_subset_Ioo_right hθτ_le)
      exact le_trans hstep1 hstep2
    rw [integral_const_mul] at hsub_le
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsub_le (by linarith : _ ≤ u τ + C_u * τ))
      (by linarith : 0 ≤ 1 + θ)
    have hcancel : (1 + θ) * ((1 / (1 + θ)) * N (θ * τ)) = N (θ * τ) := by
      field_simp [(show (1 : ℝ) + θ ≠ 0 by linarith)]
    linarith
  -- Kernel inequality 2: `u τ ≤ N (τ / θ) + θ * N r + C_u * τ` for `0 < θ < 1`, `0 < τ`, `τ / θ < r`.
  have hker2 : ∀ θ τ : ℝ, 0 < θ → θ < 1 → 0 < τ → τ / θ < r →
      u τ ≤ N (τ / θ) + θ * N r + C_u * τ := by
    intro θ τ hθ0 hθ1 hτ0 hτθr
    have hτr : τ < r := by
      have : τ < τ / θ := lt_div_iff₀ hθ0 |>.mpr (by nlinarith)
      linarith
    have hrep := (abs_le.mp (hu_rep τ hτ0 hτr)).2
    have hsplit :
        (∫ ε in Set.Ioo (0 : ℝ) r, (τ * ρ ε) / (ε * (ε + τ))) =
        (∫ ε in Set.Ioo (0 : ℝ) (τ / θ), (τ * ρ ε) / (ε * (ε + τ))) +
        (∫ ε in Set.Ico (τ / θ) r, (τ * ρ ε) / (ε * (ε + τ))) := by
      have hunion : Set.Ioo (0 : ℝ) r = Set.Ioo (0 : ℝ) (τ / θ) ∪ Set.Ico (τ / θ) r :=
        (Set.Ioo_union_Ico_eq_Ioo (div_pos hτ0 hθ0) hτθr.le).symm
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) (τ / θ)) (Set.Ico (τ / θ) r) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        ((hkern_int τ hτ0).mono_set (Set.Ioo_subset_Ioo_right hτθr.le))
        ((hkern_int τ hτ0).mono_set (Set.Ico_subset_Ioo_left (div_pos hτ0 hθ0)))]
    have hpart1 :
        (∫ ε in Set.Ioo (0 : ℝ) (τ / θ), (τ * ρ ε) / (ε * (ε + τ))) ≤ N (τ / θ) := by
      apply setIntegral_mono_ae_restrict
        ((hkern_int τ hτ0).mono_set (Set.Ioo_subset_Ioo_right hτθr.le))
        (hρ_int.mono_set (Set.Ioo_subset_Ioo_right hτθr.le))
      have hρ_sub := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hτθr.le) hρ_nn
      filter_upwards [hρ_sub, ae_restrict_mem measurableSet_Ioo] with ε hnn hε
      have hle : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1])
      calc
        (τ * ρ ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (ρ ε / ε) := by
          rw [div_mul_div_comm, mul_comm (ε + τ) ε]
        _ ≤ 1 * (ρ ε / ε) := mul_le_mul_of_nonneg_right hle (div_nonneg hnn hε.1.le)
        _ = ρ ε / ε := one_mul _
    have hpart2 :
        (∫ ε in Set.Ico (τ / θ) r, (τ * ρ ε) / (ε * (ε + τ))) ≤ θ * N r := by
      have h1 :
          (∫ ε in Set.Ico (τ / θ) r, (τ * ρ ε) / (ε * (ε + τ))) ≤
            ∫ ε in Set.Ico (τ / θ) r, θ * (ρ ε / ε) := by
        apply setIntegral_mono_ae_restrict
          ((hkern_int τ hτ0).mono_set (Set.Ico_subset_Ioo_left (div_pos hτ0 hθ0)))
          ((hρ_int.mono_set (Set.Ico_subset_Ioo_left (div_pos hτ0 hθ0))).const_mul θ)
        have hρ_sub := ae_restrict_of_ae_restrict_of_subset (Set.Ico_subset_Ioo_left (div_pos hτ0 hθ0)) hρ_nn
        filter_upwards [hρ_sub, ae_restrict_mem measurableSet_Ico] with ε hnn hε
        have hεp : 0 < ε := lt_of_lt_of_le (div_pos hτ0 hθ0) hε.1
        have hle : τ / (ε + τ) ≤ θ := by
          rw [div_le_iff₀ (by linarith)]
          have : τ ≤ θ * ε := (div_le_iff₀ hθ0).mp hε.1 |>.trans_eq (mul_comm _ _)
          nlinarith
        calc
          (τ * ρ ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (ρ ε / ε) := by
            rw [div_mul_div_comm, mul_comm (ε + τ) ε]
          _ ≤ θ * (ρ ε / ε) := mul_le_mul_of_nonneg_right hle (div_nonneg hnn hεp.le)
      have h2 : (∫ ε in Set.Ico (τ / θ) r, θ * (ρ ε / ε)) ≤ θ * N r := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ hθ0.le
        apply setIntegral_mono_set hρ_int
        · filter_upwards [hρ_nn, ae_restrict_mem measurableSet_Ioo] with ε hnn hε
          exact div_nonneg hnn hε.1.le
        · exact Eventually.of_forall (Set.Ico_subset_Ioo_left (div_pos hτ0 hθ0))
      exact le_trans h1 h2
    linarith
  have hlog_top : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun t : ℝ => (1 : ℝ) / t) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp h1
  constructor
  · -- Part 1: Upper bound transfer (`log(1/t) * N t ≤ B + ε`).
    intro B hB hu_ub ε hε
    let θ : ℝ := min (1 / 2) (ε / (4 * (B + 1)))
    have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hθB : θ * B ≤ ε / 4 := by
      have h1 : θ ≤ ε / (4 * (B + 1)) := min_le_right _ _
      have h2 : θ * (4 * (B + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp h1
      nlinarith
    -- Pull `hu_ub` back along `t ↦ t / θ`:
    have hdiv_tendsto : Tendsto (fun t : ℝ => t / θ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).div_const θ
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact div_pos ht hθ0

    have hrat_lim' : Tendsto (fun t : ℝ => Real.log (1 / t) / Real.log (1 / (t / θ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hconst : Tendsto (fun t : ℝ => Real.log (1 / θ) / Real.log (1 / (t / θ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hlog_top.comp hdiv_tendsto)
      have h1 : Tendsto (fun t : ℝ => (1 : ℝ) + Real.log (1 / θ) / Real.log (1 / (t / θ)))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa using tendsto_const_nhds.add hconst
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hθ0] with t ⟨ht0, htθ⟩
      have hdiv_lt1 : t / θ < 1 := (div_lt_one hθ0).mpr htθ
      have hlogp : 0 < Real.log (1 / (t / θ)) := Real.log_pos (one_lt_one_div (div_pos ht0 hθ0) hdiv_lt1)
      have hsplit : Real.log (1 / t) = Real.log (1 / (t / θ)) + Real.log (1 / θ) := by
        have hprod : 1 / t = (1 / (t / θ)) * (1 / θ) := by field_simp [ht0.ne', hθ0.ne']
        rw [hprod, Real.log_mul (by positivity) (by positivity)]
      rw [hsplit, add_div, div_self hlogp.ne']
    have hrem_lim : Tendsto (fun t : ℝ => (1 + θ) * C_u * ((t / θ) * Real.log (1 / t)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 := tendsto_mul_log_inv_zero.const_mul ((1 + θ) * C_u / θ)
      rw [mul_zero] at h1
      refine h1.congr fun t => ?_; ring
    have hrat_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        (1 + θ) * B * (Real.log (1 / t) / Real.log (1 / (t / θ))) ≤ (1 + θ) * B + ε / 4 := by
      have hlim : Tendsto (fun t : ℝ => (1 + θ) * B * (Real.log (1 / t) / Real.log (1 / (t / θ))))
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 + θ) * B)) := by
        simpa using hrat_lim'.const_mul ((1 + θ) * B)
      exact hlim.eventually (ge_mem_nhds (by linarith : (1 + θ) * B < (1 + θ) * B + ε / 4))
    have hrem_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        (1 + θ) * C_u * ((t / θ) * Real.log (1 / t)) ≤ ε / 4 :=
      hrem_lim.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hdiv_tendsto.eventually hu_ub, hrat_ev, hrem_ev,
      Ioo_mem_nhdsGT (lt_min (mul_pos hθ0 hr) hθ0)] with t hub hrat hrem ⟨ht0, htmin⟩
    have htθr : t / θ < r := (div_lt_iff₀ hθ0).mpr (by linarith [lt_of_lt_of_le htmin (min_le_left _ _)])
    have htθ1 : t / θ < 1 := (div_lt_one hθ0).mpr (lt_of_lt_of_le htmin (min_le_right _ _))
    have hlog_τ : 0 < Real.log (1 / (t / θ)) := Real.log_pos (one_lt_one_div (div_pos ht0 hθ0) htθ1)
    have hlog_t : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht0 (lt_trans (lt_of_lt_of_le htmin (min_le_right _ _)) hθ1))
    have hk := hker1 θ (t / θ) hθ0 hθ1 (div_pos ht0 hθ0) htθr
    rw [mul_div_cancel₀ t hθ0.ne'] at hk
    have hu_le : u (t / θ) ≤ B / Real.log (1 / (t / θ)) :=
      (le_div_iff₀' hlog_τ).mpr hub
    have h1 : Real.log (1 / t) * N t ≤ Real.log (1 / t) * ((1 + θ) * (u (t / θ) + C_u * (t / θ))) :=
      mul_le_mul_of_nonneg_left hk hlog_t.le
    have h2 : Real.log (1 / t) * ((1 + θ) * (u (t / θ) + C_u * (t / θ))) ≤
        (1 + θ) * B * (Real.log (1 / t) / Real.log (1 / (t / θ))) +
          (1 + θ) * C_u * ((t / θ) * Real.log (1 / t)) := by
      have h3 : Real.log (1 / t) * ((1 + θ) * u (t / θ)) ≤
          (1 + θ) * B * (Real.log (1 / t) / Real.log (1 / (t / θ))) := by
        have hm := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ Real.log (1 / t) * (1 + θ))
        have hr1 : Real.log (1 / t) * (1 + θ) * u (t / θ) = Real.log (1 / t) * ((1 + θ) * u (t / θ)) := by ring
        have hr2 : Real.log (1 / t) * (1 + θ) * (B / Real.log (1 / (t / θ))) =
            (1 + θ) * B * (Real.log (1 / t) / Real.log (1 / (t / θ))) := by ring
        linarith
      linarith
    linarith
  · -- Part 2: Lower bound transfer (`A - ε ≤ log(1/t) * N t`) using `θ(t) = (log(1/t))⁻²`, `τ(t) = θ(t) * t`!
    intro A hA hu_lb ε hε
    let θOf : ℝ → ℝ := fun t => (Real.log (1 / t)) ^ (-(2 : ℤ))
    let τOf : ℝ → ℝ := fun t => θOf t * t
    have hτ_tendsto : Tendsto τOf (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hθ0 : Tendsto θOf (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => ((Real.log (1 / t)) ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_top)
          refine h1.congr fun t => ?_; dsimp [θOf]; rw [zpow_neg, zpow_two, sq]
        simpa using hθ0.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ⟨ht0, ht2⟩
        have hlogp : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht0 (by linarith))
        show 0 < θOf t * t
        dsimp [θOf]; rw [zpow_neg, zpow_two]; positivity
    -- Ratio `log(1/t) / log(1/τOf t) → 1` since `log(1/τOf t) = log(1/t) + 2 log(log(1/t))`!
    have hrat_lim : Tendsto (fun t : ℝ => Real.log (1 / t) / Real.log (1 / τOf t))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hlog_div : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2_lim : Tendsto (fun t : ℝ => 2 * Real.log (Real.log (1 / t)) / Real.log (1 / t))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := (hlog_div.comp hlog_top).const_mul 2
        rw [mul_zero] at h1
        refine h1.congr fun t => ?_
        simp only [Function.comp_def]; ring
      have hinv_lim : Tendsto (fun t : ℝ => (1 + 2 * Real.log (Real.log (1 / t)) / Real.log (1 / t))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add h2_lim
        rw [add_zero] at hadd
        have hinv := hadd.inv₀ one_ne_zero
        rwa [inv_one] at hinv
      refine hinv_lim.congr' ?_
      filter_upwards [hlog_top.eventually (eventually_gt_atTop (1 : ℝ)), self_mem_nhdsWithin] with t hlog1 ht0
      have ht0' : 0 < t := ht0
      have hlogp : 0 < Real.log (1 / t) := by linarith
      have hsplit : Real.log (1 / τOf t) = Real.log (1 / t) + 2 * Real.log (Real.log (1 / t)) := by
        have h1 : 1 / τOf t = (1 / t) * (Real.log (1 / t)) ^ 2 := by
          dsimp [τOf, θOf]; rw [zpow_neg, zpow_two, sq]; field_simp [ht0'.ne', hlogp.ne']
        rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      rw [hsplit]
      field_simp [hlogp.ne', (show Real.log (1 / t) + 2 * Real.log (Real.log (1 / t)) ≠ 0 by
        have : 0 < Real.log (Real.log (1 / t)) := Real.log_pos hlog1; linarith)]
    have hNr_lim : Tendsto (fun t : ℝ => N r / Real.log (1 / t)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hCu_lim : Tendsto (fun t : ℝ => C_u * (t / Real.log (1 / t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t / Real.log (1 / t)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).div_atTop hlog_top
      simpa using h1.const_mul C_u
    have hrat_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        A - ε / 3 ≤ A * (Real.log (1 / t) / Real.log (1 / τOf t)) := by
      have hlim : Tendsto (fun t : ℝ => A * (Real.log (1 / t) / Real.log (1 / τOf t)))
          (𝓝[>] (0 : ℝ)) (𝓝 A) := by simpa using hrat_lim.const_mul A
      exact hlim.eventually (le_mem_nhds (by linarith : A - ε / 3 < A))
    have hNr_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), N r / Real.log (1 / t) ≤ ε / 3 :=
      hNr_lim.eventually (ge_mem_nhds (by positivity))
    have hCu_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), C_u * (t / Real.log (1 / t)) ≤ ε / 3 :=
      hCu_lim.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hτ_tendsto.eventually hu_lb, hrat_ev, hNr_ev, hCu_ev,
      hlog_top.eventually (eventually_gt_atTop (2 : ℝ)), Ioo_mem_nhdsGT (lt_min hr (by norm_num : (0 : ℝ) < 1 / 2))]
      with t hlb hrat hNr hCu hlog2 ⟨ht0, htmin⟩
    have htr : t < r := lt_of_lt_of_le htmin (min_le_left _ _)
    have hlogp : 0 < Real.log (1 / t) := by linarith
    have hθ0 : 0 < θOf t := by dsimp [θOf]; rw [zpow_neg, zpow_two]; positivity
    have hθ1 : θOf t < 1 := by
      dsimp [θOf]; rw [zpow_neg, zpow_two, inv_lt_one₀ (mul_pos hlogp hlogp)]; nlinarith
    have hτ_div : τOf t / θOf t = t := by dsimp [τOf]; exact mul_div_cancel_left₀ t hθ0.ne'
    have hτ0 : 0 < τOf t := mul_pos hθ0 ht0
    have hτ_lt1 : τOf t < 1 := by
      have ht2 : t < 1 / 2 := lt_of_lt_of_le htmin (min_le_right _ _)
      dsimp [τOf]; nlinarith
    have hlog_τ : 0 < Real.log (1 / τOf t) := Real.log_pos (one_lt_one_div hτ0 hτ_lt1)
    have hk := hker2 (θOf t) (τOf t) hθ0 hθ1 hτ0 (by rw [hτ_div]; exact htr)
    rw [hτ_div] at hk
    have hu_ge : A / Real.log (1 / τOf t) ≤ u (τOf t) := (div_le_iff₀' hlog_τ).mpr hlb
    have hmul := mul_le_mul_of_nonneg_left (le_trans hu_ge hk) hlogp.le
    have hrew1 : Real.log (1 / t) * (A / Real.log (1 / τOf t)) =
        A * (Real.log (1 / t) / Real.log (1 / τOf t)) := by ring
    have hrew2 : Real.log (1 / t) * (θOf t * N r) = N r / Real.log (1 / t) := by
      dsimp [θOf]; rw [zpow_neg, zpow_two]; field_simp [hlogp.ne']
    have hrew3 : Real.log (1 / t) * (C_u * τOf t) = C_u * (t / Real.log (1 / t)) := by
      dsimp [τOf, θOf]; rw [zpow_neg, zpow_two]; field_simp [hlogp.ne']
    linarith

/-- Step 5 (Change of variable `ε = 2√(m² + k²) - 2m` from `N(t)` to `scat3DMean`):
For `φ(κ) = 2√(m² + κ²) - 2m` and `N(t) = ∫_0^t ρ(ε)/ε dε`:
(1) `IntegrableOn (fun k => (1 - (s0 k).re) / k) (Set.Ioo 0 κ) volume` for small `κ > 0`,
(2) `Real.log (1 / φ κ) * N (φ κ) / ((64 * m * Z² / π) * scat3DMean s0 κ)` is sandwiched by
    `((32 * m * Z² / π) / (16 * (√(m²+κ²)+m) * Z² / π)) * (2 / (log(1/φ κ) / log(1/κ)))` —
    concretely, for any `0 ≤ a ≤ b`:
    - if `∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, a - ε ≤ log(1/t) * N t`, then `∀ ε > 0, ∀ᶠ κ in 𝓝[>] 0, (π / (64 m Z²)) * a - ε ≤ scat3DMean s0 κ`,
    - if `∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, log(1/t) * N t ≤ b + ε`, then `∀ ε > 0, ∀ᶠ κ in 𝓝[>] 0, scat3DMean s0 κ ≤ (π / (64 m Z²)) * b + ε`! -/
theorem lem_6_6_change_of_var_N_to_s0 (S : Slow3DInputs) :
    let N : ℝ → ℝ := fun t => ∫ ε in Set.Ioo (0 : ℝ) t, ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε
    (∀ κ : ℝ, 0 < κ → massFromK S.m κ < 2 * S.m + S.r →
      IntegrableOn (fun k : ℝ => (1 - (S.s0 k).re) / k) (Set.Ioo (0 : ℝ) κ) volume ∧
      (32 * S.m * S.Z ^ 2 / Real.pi) * (∫ k in Set.Ioo (0 : ℝ) κ, (1 - (S.s0 k).re) / k) ≤
        N (massFromK S.m κ - 2 * S.m) ∧
      N (massFromK S.m κ - 2 * S.m) ≤
        (16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 / Real.pi) *
          (∫ k in Set.Ioo (0 : ℝ) κ, (1 - (S.s0 k).re) / k)) := by
  dsimp only
  intro κ hκ0 hM_lt
  set φ : ℝ → ℝ := fun k => massFromK S.m k - 2 * S.m
  have hφ_deriv : ∀ k ∈ Set.Ioo (0 : ℝ) κ,
      HasDerivWithinAt φ (2 * k / Real.sqrt (S.m ^ 2 + k ^ 2)) (Set.Ioo (0 : ℝ) κ) k := by
    intro k hk
    have hsq_pos : 0 < S.m ^ 2 + k ^ 2 := by positivity [S.hm]
    have h1 : HasDerivAt (fun x : ℝ => S.m ^ 2 + x ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_pow 2 k).const_add (S.m ^ 2)
    have h2 : HasDerivAt φ (2 * (1 / (2 * Real.sqrt (S.m ^ 2 + k ^ 2)) * (2 * k))) k := by
      dsimp [φ, massFromK]
      have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (S.m ^ 2 + x ^ 2))
          (1 / (2 * Real.sqrt (S.m ^ 2 + k ^ 2)) * (2 * k)) k := by
        simpa only [Function.comp_def] using (hasDerivAt_sqrt_of_pos hsq_pos).comp k h1
      exact (hsq.const_mul 2).sub_const (2 * S.m)
    have hval : 2 * (1 / (2 * Real.sqrt (S.m ^ 2 + k ^ 2)) * (2 * k)) =
        2 * k / Real.sqrt (S.m ^ 2 + k ^ 2) := by ring
    rw [hval] at h2
    exact h2.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) κ) := by
    intro a ha b hb hab
    dsimp [φ, massFromK] at hab
    have hsq : Real.sqrt (S.m ^ 2 + a ^ 2) = Real.sqrt (S.m ^ 2 + b ^ 2) := by linarith
    have h2 : S.m ^ 2 + a ^ 2 = S.m ^ 2 + b ^ 2 := by
      have := congr_arg (fun t : ℝ => t ^ 2) hsq
      rwa [Real.sq_sqrt (by positivity [S.hm]), Real.sq_sqrt (by positivity [S.hm])] at this
    nlinarith [ha.1, hb.1]
  have hφ_image : φ '' Set.Ioo (0 : ℝ) κ = Set.Ioo (0 : ℝ) (φ κ) := by
    ext y
    constructor
    · rintro ⟨k, ⟨hk0, hkκ⟩, rfl⟩
      dsimp [φ, massFromK]
      constructor
      · have : S.m < Real.sqrt (S.m ^ 2 + k ^ 2) := by
          rw [Real.lt_sqrt S.hm.le]; nlinarith
        linarith
      · have : Real.sqrt (S.m ^ 2 + k ^ 2) < Real.sqrt (S.m ^ 2 + κ ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity [S.hm]) (by nlinarith)
        linarith
    · intro ⟨hy0, hyκ⟩
      -- Explicit inverse `k = √((y/2 + m)² - m²)`!
      let k : ℝ := Real.sqrt ((y / 2 + S.m) ^ 2 - S.m ^ 2)
      have hk_in : (y / 2 + S.m) ^ 2 - S.m ^ 2 > 0 := by nlinarith [S.hm]
      have hk0 : 0 < k := Real.sqrt_pos.mpr hk_in
      have hkκ : k < κ := by
        dsimp [k, φ, massFromK] at *
        rw [Real.sqrt_lt' hκ0]
        have hlt : y / 2 + S.m < Real.sqrt (S.m ^ 2 + κ ^ 2) := by linarith
        have hsq := pow_lt_pow_left₀ hlt (by linarith [S.hm]) (by decide : 2 ≠ 0)
        rw [Real.sq_sqrt (by positivity [S.hm])] at hsq
        linarith
      refine ⟨k, ⟨hk0, hkκ⟩, ?_⟩
      dsimp [φ, massFromK, k]
      rw [Real.sq_sqrt hk_in.le]
      have : S.m ^ 2 + ((y / 2 + S.m) ^ 2 - S.m ^ 2) = (y / 2 + S.m) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith [S.hm])]
      ring
  -- Change of variable via `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`!
  have hcov_eq :
      (∫ ε in Set.Ioo (0 : ℝ) (φ κ), ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε) =
        ∫ k in Set.Ioo (0 : ℝ) κ,
          |2 * k / Real.sqrt (S.m ^ 2 + k ^ 2)| *
            (((S.J0_bv (2 * S.m + φ k)).im / Real.pi) / φ k) := by
    rw [← hφ_image]
    simpa [smul_eq_mul] using
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioo hφ_deriv hφ_inj
        (fun ε : ℝ => ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε)
  -- Integrability transfer via `integrableOn_image_iff_integrableOn_abs_deriv_smul`!
  have hφ_sub : Set.Ioo (0 : ℝ) (φ κ) ⊆ Set.Ioo (0 : ℝ) S.r :=
    Set.Ioo_subset_Ioo_right (by dsimp [φ]; linarith)
  have hρ_int := (lem_6_2c_spec_to_u_rep S).2.1
  have hcov_int :
      IntegrableOn
        (fun k : ℝ => |2 * k / Real.sqrt (S.m ^ 2 + k ^ 2)| *
          (((S.J0_bv (2 * S.m + φ k)).im / Real.pi) / φ k))
        (Set.Ioo (0 : ℝ) κ) volume := by
    have hint_img : IntegrableOn (fun ε : ℝ => ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε)
        (φ '' Set.Ioo (0 : ℝ) κ) volume := by
      rw [hφ_image]; exact hρ_int.mono_set hφ_sub
    simpa [smul_eq_mul] using
      (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioo hφ_deriv hφ_inj
        (fun ε : ℝ => ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε)).mp hint_img
  -- Pointwise identity a.e. on `(0, κ)`:
  -- `|2 k / √(m²+k²)| * ((Im J0_bv(M(k)) / π) / φ(k)) = (16 Z² / π) * (√(m²+k²) + m) * ((1 - Re s0(k)) / k)`!
  have hpoint_ae :
      ∀ᵐ k : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) κ)),
        |2 * k / Real.sqrt (S.m ^ 2 + k ^ 2)| *
            (((S.J0_bv (2 * S.m + φ k)).im / Real.pi) / φ k) =
          (16 * (Real.sqrt (S.m ^ 2 + k ^ 2) + S.m) * S.Z ^ 2 / Real.pi) *
            ((1 - (S.s0 k).re) / k) ∧
        0 ≤ (1 - (S.s0 k).re) / k := by
    filter_upwards [ae_restrict_of_ae S.hphase_3d, ae_restrict_of_ae S.hs0_le_one,
      ae_restrict_mem measurableSet_Ioo] with k hph hs1 hk
    have hMk_lt : massFromK S.m k < 2 * S.m + S.r := by
      have : massFromK S.m k < massFromK S.m κ := by
        unfold massFromK
        have := Real.sqrt_lt_sqrt (by positivity [S.hm]) (by nlinarith [hk.1, hk.2] : S.m ^ 2 + k ^ 2 < S.m ^ 2 + κ ^ 2)
        linarith
      linarith
    have hphk := hph hk.1 hMk_lt
    have hMpos : 0 < massFromK S.m k := by unfold massFromK; positivity [S.hm]
    have hU : ‖(1 : ℂ) + Complex.I * S.J0_bv (massFromK S.m k) /
        ((8 * S.Z ^ 2 * massFromK S.m k : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← hphk]; exact hs1 hk.1
    have hualg := lem_6_1_unitarity_algebra S.hZ hMpos hU
    have h1re : 1 - (S.s0 k).re = (S.J0_bv (massFromK S.m k)).im / (8 * S.Z ^ 2 * massFromK S.m k) := by
      rw [hphk]; exact hualg.2.2.1
    have hsq_pos : 0 < Real.sqrt (S.m ^ 2 + k ^ 2) := Real.sqrt_pos.mpr (by positivity [S.hm])
    have hφ_pos : 0 < φ k := by
      dsimp [φ, massFromK]
      have : S.m < Real.sqrt (S.m ^ 2 + k ^ 2) := by rw [Real.lt_sqrt S.hm.le]; nlinarith [hk.1]
      linarith
    have hφ_rat : φ k * (Real.sqrt (S.m ^ 2 + k ^ 2) + S.m) = 2 * k ^ 2 := by
      dsimp [φ, massFromK]
      have hsq : Real.sqrt (S.m ^ 2 + k ^ 2) ^ 2 = S.m ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity [S.hm])
      nlinarith
    have h2m_φ : 2 * S.m + φ k = massFromK S.m k := by dsimp [φ]; ring
    constructor
    · rw [abs_of_pos (div_pos (by linarith [hk.1]) hsq_pos), h2m_φ, h1re]
      have hM_eq : massFromK S.m k = 2 * Real.sqrt (S.m ^ 2 + k ^ 2) := rfl
      have hsum_pos : 0 < Real.sqrt (S.m ^ 2 + k ^ 2) + S.m := by linarith [S.hm]
      have hφ_eq : φ k = 2 * k ^ 2 / (Real.sqrt (S.m ^ 2 + k ^ 2) + S.m) := by
        rw [eq_div_iff hsum_pos.ne']; exact hφ_rat
      rw [hM_eq, hφ_eq]
      field_simp [hsq_pos.ne', Real.pi_ne_zero, S.hZ.ne', hk.1.ne', hsum_pos.ne']
      ring
    · rw [h1re]; positivity [hualg.2.1, S.hZ, hMpos, hk.1]
  -- Deduce integrability of `(1 - (s0 k).re) / k` on `(0, κ)`!
  have hint_s0 : IntegrableOn (fun k : ℝ => (1 - (S.s0 k).re) / k) (Set.Ioo (0 : ℝ) κ) volume := by
    have hmeas : AEStronglyMeasurable (fun k : ℝ => (1 - (S.s0 k).re) / k)
        (volume.restrict (Set.Ioo (0 : ℝ) κ)) := by
      have h1 : AEStronglyMeasurable (fun k : ℝ => 1 - (S.s0 k).re)
          (volume.restrict (Set.Ioo (0 : ℝ) κ)) :=
        aestronglyMeasurable_const.sub (Complex.continuous_re.comp_aestronglyMeasurable S.hs0_meas.restrict)
      have hinv : ContinuousOn (fun k : ℝ => k⁻¹) (Set.Ioo (0 : ℝ) κ) :=
        ContinuousOn.inv₀ continuousOn_id (fun k hk => hk.1.ne')
      simpa [div_eq_mul_inv, Pi.mul_def] using h1.mul (hinv.aestronglyMeasurable measurableSet_Ioo)
    refine (hcov_int.const_mul (Real.pi / (32 * S.m * S.Z ^ 2))).mono' hmeas ?_
    filter_upwards [hpoint_ae, ae_restrict_mem measurableSet_Ioo] with k ⟨heq, hnn⟩ hk
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, heq]
    have hsq_ge : S.m ≤ Real.sqrt (S.m ^ 2 + k ^ 2) := by
      rw [Real.le_sqrt S.hm.le (by positivity [S.hm])]; nlinarith
    have hc_ge : 32 * S.m * S.Z ^ 2 / Real.pi ≤
        16 * (Real.sqrt (S.m ^ 2 + k ^ 2) + S.m) * S.Z ^ 2 / Real.pi := by
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      nlinarith [sq_pos_of_pos S.hZ]
    have h1 := mul_le_mul_of_nonneg_right hc_ge hnn
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity [Real.pi_pos, S.hm, S.hZ] : 0 ≤ Real.pi / (32 * S.m * S.Z ^ 2))
    have hcancel : Real.pi / (32 * S.m * S.Z ^ 2) * (32 * S.m * S.Z ^ 2 / Real.pi * ((1 - (S.s0 k).re) / k)) =
        (1 - (S.s0 k).re) / k := by
      field_simp [Real.pi_ne_zero, S.hm.ne', S.hZ.ne']
    linarith
  refine ⟨hint_s0, ?_, ?_⟩
  · -- Lower sandwich `32 m Z² / π * ∫_0^κ ≤ N (φ κ)`
    rw [hcov_eq, ← integral_const_mul]
    apply setIntegral_mono_ae_restrict (hint_s0.const_mul _) hcov_int
    filter_upwards [hpoint_ae, ae_restrict_mem measurableSet_Ioo] with k ⟨heq, hnn⟩ hk
    rw [heq]
    have hsq_ge : S.m ≤ Real.sqrt (S.m ^ 2 + k ^ 2) := by
      rw [Real.le_sqrt S.hm.le (by positivity [S.hm])]; nlinarith
    apply mul_le_mul_of_nonneg_right _ hnn
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    nlinarith [sq_pos_of_pos S.hZ]
  · -- Upper sandwich `N (φ κ) ≤ 16 (√(m²+κ²)+m) Z² / π * ∫_0^κ`
    rw [hcov_eq, ← integral_const_mul]
    apply setIntegral_mono_ae_restrict hcov_int (hint_s0.const_mul _)
    filter_upwards [hpoint_ae, ae_restrict_mem measurableSet_Ioo] with k ⟨heq, hnn⟩ hk
    rw [heq]
    have hsq_le : Real.sqrt (S.m ^ 2 + k ^ 2) ≤ Real.sqrt (S.m ^ 2 + κ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hk.1, hk.2])
    apply mul_le_mul_of_nonneg_right _ hnn
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    nlinarith [sq_pos_of_pos S.hZ]

/-- Helper: `log(1 / (massFromK m κ - 2 m)) / log(1 / κ) → 2` as `κ → 0⁺`. -/
lemma tendsto_log_phi_div_log_kappa {m : ℝ} (hm : 0 < m) :
    Tendsto (fun κ : ℝ => Real.log (1 / (massFromK m κ - 2 * m)) / Real.log (1 / κ))
      (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have hlog_top : Tendsto (fun κ : ℝ => Real.log (1 / κ)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun κ : ℝ => (1 : ℝ) / κ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp h1
  have hconst_lim : Tendsto
      (fun κ : ℝ => Real.log ((Real.sqrt (m ^ 2 + κ ^ 2) + m) / 2) / Real.log (1 / κ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun κ : ℝ => Real.log ((Real.sqrt (m ^ 2 + κ ^ 2) + m) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.log m)) := by
      have hc : Continuous (fun κ : ℝ => Real.log ((Real.sqrt (m ^ 2 + κ ^ 2) + m) / 2)) := by
        apply Continuous.log (by fun_prop)
        intro κ
        have : 0 ≤ Real.sqrt (m ^ 2 + κ ^ 2) := Real.sqrt_nonneg _
        linarith
      have hv : Real.log ((Real.sqrt (m ^ 2 + (0 : ℝ) ^ 2) + m) / 2) = Real.log m := by
        rw [zero_pow (by decide), add_zero, Real.sqrt_sq hm.le]
        congr 1; ring
      rw [← hv]; exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hnum.div_atTop hlog_top
  have hsum : Tendsto
      (fun κ : ℝ => (2 : ℝ) + Real.log ((Real.sqrt (m ^ 2 + κ ^ 2) + m) / 2) / Real.log (1 / κ))
      (𝓝[>] (0 : ℝ)) (𝓝 2) := by simpa using tendsto_const_nhds.add hconst_lim
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨hκ0, hκ1⟩
  have hlogp : 0 < Real.log (1 / κ) := Real.log_pos (one_lt_one_div hκ0 hκ1)
  have hφ_eq : massFromK m κ - 2 * m = 2 * κ ^ 2 / (Real.sqrt (m ^ 2 + κ ^ 2) + m) := by
    unfold massFromK
    have hsum_pos : 0 < Real.sqrt (m ^ 2 + κ ^ 2) + m := by linarith [Real.sqrt_nonneg (m ^ 2 + κ ^ 2)]
    rw [eq_div_iff hsum_pos.ne']
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + κ ^ 2)
    nlinarith
  have h1 : Real.log (1 / (massFromK m κ - 2 * m)) =
      2 * Real.log (1 / κ) + Real.log ((Real.sqrt (m ^ 2 + κ ^ 2) + m) / 2) := by
    rw [hφ_eq, one_div, inv_div]
    have hrew : (Real.sqrt (m ^ 2 + κ ^ 2) + m) / (2 * κ ^ 2) =
        (1 / κ) ^ 2 * ((Real.sqrt (m ^ 2 + κ ^ 2) + m) / 2) := by
      field_simp [hκ0.ne']
    rw [hrew, Real.log_mul (by positivity) (by
      have : 0 ≤ Real.sqrt (m ^ 2 + κ ^ 2) := Real.sqrt_nonneg _; linarith), Real.log_pow]
    push_cast; ring
  rw [h1, add_div (2 * Real.log (1 / κ)) _ (Real.log (1 / κ)), mul_div_cancel_right₀ (2 : ℝ) hlogp.ne']

/-- Exact bridge from below-threshold `log(1/τ) * (-J_0(2m - τ))` bounds to `scat3DMean S.s0`:
Used for BOTH Proposition 6.1 (`[16 π m Z², 32 π m Z²] → [π²/4, π²/2]`) AND Theorem 7.1(i)
(`32 π m Z² → π²/2`)! -/
theorem thm_6_7_bridge_J0_to_scat3DMean (S : Slow3DInputs) :
    (∀ A : ℝ, 0 ≤ A →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), A - ε ≤ Real.log (1 / τ) * (-S.J0 (2 * S.m - τ))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ),
        (Real.pi / (64 * S.m * S.Z ^ 2)) * A - ε ≤ scat3DMean S.s0 κ) ∧
    (∀ B : ℝ, 0 ≤ B →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), Real.log (1 / τ) * (-S.J0 (2 * S.m - τ)) ≤ B + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ),
        scat3DMean S.s0 κ ≤ (Real.pi / (64 * S.m * S.Z ^ 2)) * B + ε) := by
  rcases lem_6_2c_spec_to_u_rep S with ⟨_, hρ_int, u0, _, hu_rep, _, hreal_lim⟩
  have hJ0_zero := (lem_6_4_upper_bound_J0 S).2.1
  have hu0 : u0 = 0 := by
    have hmap : Tendsto (fun τ : ℝ => 2 * S.m - τ) (𝓝[>] (0 : ℝ)) (𝓝[<] (2 * S.m)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun τ : ℝ => 2 * S.m - τ) (𝓝[>] (0 : ℝ)) (𝓝 (2 * S.m - 0)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa using h1
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        have : 0 < τ := hτ
        show 2 * S.m - τ < 2 * S.m
        linarith
    have h0 : Tendsto (fun τ : ℝ => S.J0 (2 * S.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hJ0_zero.comp hmap
    have heq := tendsto_nhds_unique hreal_lim h0
    linarith
  have hρ_nn : ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) S.r)),
      0 ≤ (S.J0_bv (2 * S.m + ε)).im / Real.pi := by
    filter_upwards [ae_restrict_of_ae S.hJ0_bv_unitary, ae_restrict_mem measurableSet_Ioo] with ε hU hε
    have him := (lem_6_1_unitarity_algebra S.hZ (by linarith [S.hm, hε.1]) (hU hε)).2.1
    exact div_nonneg him Real.pi_pos.le
  have hu_rep' : ∀ τ : ℝ, 0 < τ → τ < S.r →
      |(-S.J0 (2 * S.m - τ)) -
        ∫ ε in Set.Ioo (0 : ℝ) S.r,
          (τ * ((S.J0_bv (2 * S.m + ε)).im / Real.pi)) / (ε * (ε + τ))| ≤ S.C_h * τ := by
    intro τ hτ0 hτr
    simpa [hu0] using hu_rep τ hτ0 hτr
  rcases lem_6_5_tauberian S.hr S.hC_h hρ_nn hρ_int hu_rep' with ⟨hTaub_ub, hTaub_lb⟩
  set N : ℝ → ℝ := fun t => ∫ ε in Set.Ioo (0 : ℝ) t, ((S.J0_bv (2 * S.m + ε)).im / Real.pi) / ε
  set φ : ℝ → ℝ := fun κ => massFromK S.m κ - 2 * S.m
  have hφ_tendsto : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous φ := by dsimp [φ, massFromK]; fun_prop
      have hv : φ 0 = 0 := by dsimp [φ, massFromK]; rw [zero_pow (by decide), add_zero, Real.sqrt_sq S.hm.le]; ring
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hv] at h0
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      have hκ' : 0 < κ := hκ
      show 0 < massFromK S.m κ - 2 * S.m
      unfold massFromK
      have : S.m < Real.sqrt (S.m ^ 2 + κ ^ 2) := by rw [Real.lt_sqrt S.hm.le]; nlinarith
      linarith
  have hcov := lem_6_6_change_of_var_N_to_s0 S
  have hKpos : 0 < 64 * S.m * S.Z ^ 2 / Real.pi := by positivity [S.hm, S.hZ, Real.pi_pos]
  have hscale_lim :
      Tendsto (fun κ : ℝ =>
        Real.pi / (16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
          (Real.log (1 / φ κ) / Real.log (1 / κ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / (64 * S.m * S.Z ^ 2))) := by
    have hsq : Tendsto (fun κ : ℝ => Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) (𝓝[>] (0 : ℝ)) (𝓝 (2 * S.m)) := by
      have hc : Continuous (fun κ : ℝ => Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) := by fun_prop
      have hv : Real.sqrt (S.m ^ 2 + (0 : ℝ) ^ 2) + S.m = 2 * S.m := by
        rw [zero_pow (by decide), add_zero, Real.sqrt_sq S.hm.le]; ring
      rw [← hv]; exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlog := tendsto_log_phi_div_log_kappa S.hm
    have hden : Tendsto (fun κ : ℝ =>
        16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
          (Real.log (1 / φ κ) / Real.log (1 / κ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (64 * S.m * S.Z ^ 2)) := by
      have h1 := ((hsq.const_mul 16).mul_const (S.Z ^ 2)).mul hlog
      have hv : 16 * (2 * S.m) * S.Z ^ 2 * 2 = 64 * S.m * S.Z ^ 2 := by ring
      rwa [hv] at h1
    exact tendsto_const_nhds.div hden (by positivity [S.hm, S.hZ])
  have hscale_ub_lim :
      Tendsto (fun κ : ℝ =>
        Real.pi / (32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / (64 * S.m * S.Z ^ 2))) := by
    have hlog := tendsto_log_phi_div_log_kappa S.hm
    have hden : Tendsto (fun κ : ℝ => 32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (64 * S.m * S.Z ^ 2)) := by
      have h1 := hlog.const_mul (32 * S.m * S.Z ^ 2)
      have hv : 32 * S.m * S.Z ^ 2 * 2 = 64 * S.m * S.Z ^ 2 := by ring
      rwa [hv] at h1
    exact tendsto_const_nhds.div hden (by positivity [S.hm, S.hZ])
  constructor
  · -- Lower bound on `scat3DMean S.s0 κ`
    intro A hA hu_lb ε hε
    by_cases hA0 : A = 0
    · rw [hA0, mul_zero, zero_sub]
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨hκ0, hκ1⟩
      have hlogp : 0 < Real.log (1 / κ) := Real.log_pos (one_lt_one_div hκ0 hκ1)
      have hint_nn : 0 ≤ ∫ k in Set.Ioo (0 : ℝ) κ, (1 - (S.s0 k).re) / k := by
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_of_ae S.hs0_le_one, ae_restrict_mem measurableSet_Ioo] with k hs1 hk
        have h1 : (S.s0 k).re ≤ 1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) (hs1 hk.1))).2
        exact div_nonneg (sub_nonneg.mpr h1) hk.1.le
      unfold scat3DMean
      have : 0 ≤ Real.log (1 / κ) * ∫ k in Set.Ioo (0 : ℝ) κ, (1 - (S.s0 k).re) / k :=
        mul_nonneg hlogp.le hint_nn
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      let δ : ℝ := min (A / 2) (ε / (4 * (Real.pi / (64 * S.m * S.Z ^ 2) + 1)))
      have hδ : 0 < δ := lt_min (by linarith) (by positivity [Real.pi_pos, S.hm, S.hZ])
      have hN_lb := hTaub_lb (A - δ) (by linarith [min_le_left (A / 2) (ε / (4 * (Real.pi / (64 * S.m * S.Z ^ 2) + 1)))])
        (hu_lb δ hδ) δ hδ
      have hA2δ : 0 ≤ A - 2 * δ := by
        have : δ ≤ A / 2 := min_le_left _ _; linarith
      have hsc_ev : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ),
          (Real.pi / (64 * S.m * S.Z ^ 2)) * (A - 2 * δ) - ε / 2 ≤
            (Real.pi / (16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
              (Real.log (1 / φ κ) / Real.log (1 / κ)))) * (A - 2 * δ) := by
        have h1 := hscale_lim.mul_const (A - 2 * δ)
        exact h1.eventually (le_mem_nhds (by linarith))
      have hφ_small : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), massFromK S.m κ < 2 * S.m + S.r := by
        filter_upwards [hφ_tendsto.eventually (Ioo_mem_nhdsGT S.hr)] with κ hκ
        dsimp [φ] at hκ; linarith [hκ.2]
      have hlogφ_pos : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / φ κ) := by
        filter_upwards [hφ_tendsto.eventually (Ioo_mem_nhdsGT zero_lt_one)] with κ ⟨h1, h2⟩
        exact Real.log_pos (one_lt_one_div h1 h2)
      filter_upwards [hφ_tendsto.eventually hN_lb, hsc_ev, hφ_small, hlogφ_pos, Ioo_mem_nhdsGT zero_lt_one]
        with κ hNκ hsc hMlt hlogφp ⟨hκ0, hκ1⟩
      have hlogκp : 0 < Real.log (1 / κ) := Real.log_pos (one_lt_one_div hκ0 hκ1)
      have hcov_ub := (hcov κ hκ0 hMlt).2.2
      have hden_pos : 0 < 16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
          (Real.log (1 / φ κ) / Real.log (1 / κ)) := by
        have : 0 < Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m := by linarith [Real.sqrt_nonneg (S.m ^ 2 + κ ^ 2), S.hm]
        positivity [S.hZ]
      have hmul_log :
          Real.log (1 / φ κ) * N (φ κ) ≤
            (16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
              (Real.log (1 / φ κ) / Real.log (1 / κ)) / Real.pi) * scat3DMean S.s0 κ := by
        have h1 := mul_le_mul_of_nonneg_left hcov_ub hlogφp.le
        have hrew : Real.log (1 / φ κ) *
            ((16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 / Real.pi) *
              ∫ k in Set.Ioo (0 : ℝ) κ, (1 - (S.s0 k).re) / k) =
            (16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
              (Real.log (1 / φ κ) / Real.log (1 / κ)) / Real.pi) * scat3DMean S.s0 κ := by
          unfold scat3DMean; field_simp [hlogκp.ne', Real.pi_ne_zero]
        linarith
      have hdiv := mul_le_mul_of_nonneg_left (le_trans (by linarith : A - 2 * δ ≤ Real.log (1 / φ κ) * N (φ κ)) hmul_log)
        (by positivity [Real.pi_pos] : 0 ≤ Real.pi / (16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
          (Real.log (1 / φ κ) / Real.log (1 / κ))))
      have hcancel :
          Real.pi / (16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
            (Real.log (1 / φ κ) / Real.log (1 / κ))) *
          ((16 * (Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m) * S.Z ^ 2 *
            (Real.log (1 / φ κ) / Real.log (1 / κ)) / Real.pi) * scat3DMean S.s0 κ) =
          scat3DMean S.s0 κ := by
        have hsq_pos : Real.sqrt (S.m ^ 2 + κ ^ 2) + S.m ≠ 0 := by
          have : 0 ≤ Real.sqrt (S.m ^ 2 + κ ^ 2) := Real.sqrt_nonneg _; linarith [S.hm]
        field_simp [hden_pos.ne', Real.pi_ne_zero, hsq_pos, S.hZ.ne']
      rw [hcancel] at hdiv
      have hδ_err : (Real.pi / (64 * S.m * S.Z ^ 2)) * (2 * δ) ≤ ε / 2 := by
        have h1 : δ ≤ ε / (4 * (Real.pi / (64 * S.m * S.Z ^ 2) + 1)) := min_le_right _ _
        have h2 : δ * (4 * (Real.pi / (64 * S.m * S.Z ^ 2) + 1)) ≤ ε :=
          (le_div_iff₀ (by positivity [Real.pi_pos, S.hm, S.hZ])).mp h1
        nlinarith [Real.pi_pos, S.hm, S.hZ]
      linarith
  · -- Upper bound on `scat3DMean S.s0 κ`
    intro B hB hu_ub ε hε
    let δ : ℝ := ε / (4 * (Real.pi / (64 * S.m * S.Z ^ 2) + 1))
    have hδ : 0 < δ := by positivity [Real.pi_pos, S.hm, S.hZ]
    have hN_ub := hTaub_ub (B + δ) (by linarith) (hu_ub δ hδ) δ hδ
    have hsc_ev : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ),
        (Real.pi / (32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ)))) * (B + 2 * δ) ≤
          (Real.pi / (64 * S.m * S.Z ^ 2)) * (B + 2 * δ) + ε / 2 := by
      have h1 := hscale_ub_lim.mul_const (B + 2 * δ)
      exact h1.eventually (ge_mem_nhds (by linarith))
    have hφ_small : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), massFromK S.m κ < 2 * S.m + S.r := by
      filter_upwards [hφ_tendsto.eventually (Ioo_mem_nhdsGT S.hr)] with κ hκ
      dsimp [φ] at hκ; linarith [hκ.2]
    have hlogφ_pos : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / φ κ) := by
      filter_upwards [hφ_tendsto.eventually (Ioo_mem_nhdsGT zero_lt_one)] with κ ⟨h1, h2⟩
      exact Real.log_pos (one_lt_one_div h1 h2)
    filter_upwards [hφ_tendsto.eventually hN_ub, hsc_ev, hφ_small, hlogφ_pos, Ioo_mem_nhdsGT zero_lt_one]
      with κ hNκ hsc hMlt hlogφp ⟨hκ0, hκ1⟩
    have hlogκp : 0 < Real.log (1 / κ) := Real.log_pos (one_lt_one_div hκ0 hκ1)
    have hcov_lb := (hcov κ hκ0 hMlt).2.1
    have hden_pos : 0 < 32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ)) := by
      positivity [S.hm, S.hZ]
    have hmul_log :
        (32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ)) / Real.pi) * scat3DMean S.s0 κ ≤
          Real.log (1 / φ κ) * N (φ κ) := by
      have h1 := mul_le_mul_of_nonneg_left hcov_lb hlogφp.le
      have hrew : Real.log (1 / φ κ) *
          ((32 * S.m * S.Z ^ 2 / Real.pi) *
            ∫ k in Set.Ioo (0 : ℝ) κ, (1 - (S.s0 k).re) / k) =
          (32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ)) / Real.pi) * scat3DMean S.s0 κ := by
        unfold scat3DMean; field_simp [hlogκp.ne', Real.pi_ne_zero]
      linarith
    have hdiv := mul_le_mul_of_nonneg_left (le_trans hmul_log (by linarith : Real.log (1 / φ κ) * N (φ κ) ≤ B + 2 * δ))
      (by positivity [Real.pi_pos] : 0 ≤ Real.pi / (32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ))))
    have hcancel :
        Real.pi / (32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ))) *
        ((32 * S.m * S.Z ^ 2 * (Real.log (1 / φ κ) / Real.log (1 / κ)) / Real.pi) * scat3DMean S.s0 κ) =
        scat3DMean S.s0 κ := by
      field_simp [hden_pos.ne', Real.pi_ne_zero, S.hm.ne', S.hZ.ne']
    rw [hcancel] at hdiv
    have hδ_err : (Real.pi / (64 * S.m * S.Z ^ 2)) * (2 * δ) ≤ ε / 2 := by
      have h2 : δ * (4 * (Real.pi / (64 * S.m * S.Z ^ 2) + 1)) = ε := by
        dsimp [δ]
        exact div_mul_cancel₀ ε (by positivity [Real.pi_pos, S.hm, S.hZ])
      nlinarith [Real.pi_pos, S.hm, S.hZ]
    linarith

/-- Proposition 6.1 (`slow3:main`, 3D `φ⁴` and 3D Ising factor-of-two bounds):
For every `ε > 0`, eventually as `κ → 0⁺`,
`π² / 4 - ε ≤ log(1/κ) ∫_0^κ (1 - Re s₀(k)) / k dk ≤ π² / 2 + ε`
(equivalently, `π² / 4 ≤ liminf ≤ limsup ≤ π² / 2`). -/
theorem prop_6_1_slow3_bounds (S : Slow3DInputs) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ),
        Real.pi ^ 2 / 4 - ε ≤ scat3DMean S.s0 κ ∧
        scat3DMean S.s0 κ ≤ Real.pi ^ 2 / 2 + ε := by
  rcases lem_6_2_lower_bound_J0 S with ⟨C_lo, hC_lo, hlow⟩
  rcases lem_6_4_upper_bound_J0 S with ⟨⟨C_hi, hC_hi, hup⟩, _, _⟩
  rcases thm_6_7_bridge_J0_to_scat3DMean S with ⟨hbr_lb, hbr_ub⟩
  have hlog_top : Tendsto (fun τ : ℝ => Real.log (1 / τ)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun τ : ℝ => (1 : ℝ) / τ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp h1
  have hrat := tendsto_log_relKappa_div_log_tau S.hm
  -- Show `log(1/τ) * (-J0(2m - τ))` is eventually in `[16 π m Z² - ε, 32 π m Z² + ε]`!
  have hJ0_lb : ∀ ε : ℝ, 0 < ε → ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      16 * Real.pi * S.m * S.Z ^ 2 - ε ≤ Real.log (1 / τ) * (-S.J0 (2 * S.m - τ)) := by
    intro ε hε
    have hlim : Tendsto
        (fun τ : ℝ => Real.log (1 / τ) * (2 * Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) + C_lo)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (16 * Real.pi * S.m * S.Z ^ 2)) := by
      have hden : Tendsto
          (fun τ : ℝ => (1 / (8 * Real.pi * S.m * S.Z ^ 2)) *
            (Real.log (1 / relKappa S.m (2 * S.m - τ)) / Real.log (1 / τ)) + C_lo / Real.log (1 / τ))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / (16 * Real.pi * S.m * S.Z ^ 2))) := by
        have h1 := hrat.const_mul (1 / (8 * Real.pi * S.m * S.Z ^ 2))
        have h2 : Tendsto (fun τ : ℝ => C_lo / Real.log (1 / τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_const_nhds.div_atTop hlog_top
        have hval : (1 / (8 * Real.pi * S.m * S.Z ^ 2)) * (1 / 2) + 0 =
            1 / (16 * Real.pi * S.m * S.Z ^ 2) := by ring
        have hadd := h1.add h2; rwa [hval] at hadd
      have hinv := hden.inv₀ (by positivity [Real.pi_pos, S.hm, S.hZ])
      have hval2 : (1 / (16 * Real.pi * S.m * S.Z ^ 2))⁻¹ = 16 * Real.pi * S.m * S.Z ^ 2 := by
        rw [one_div, inv_inv]
      rw [hval2] at hinv
      refine hinv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ ⟨hτ0, hτ1⟩
      have hlogp : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
      unfold Lambda3D
      have h216 : 2 * (1 / (16 * Real.pi * S.m * S.Z ^ 2) * Real.log (1 / relKappa S.m (2 * S.m - τ))) =
          1 / (8 * Real.pi * S.m * S.Z ^ 2) * Real.log (1 / relKappa S.m (2 * S.m - τ)) := by ring
      rw [h216, ← mul_div_assoc, ← add_div, inv_div, div_eq_mul_inv, mul_comm]
    filter_upwards [hlow, hlim.eventually (le_mem_nhds (by linarith : 16 * Real.pi * S.m * S.Z ^ 2 - ε < 16 * Real.pi * S.m * S.Z ^ 2)), Ioo_mem_nhdsGT zero_lt_one]
      with τ ⟨_, hJge⟩ hlg ⟨hτ0, hτ1⟩
    have hlogp : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
    exact le_trans hlg (mul_le_mul_of_nonneg_left hJge hlogp.le)
  have hJ0_ub : ∀ ε : ℝ, 0 < ε → ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      Real.log (1 / τ) * (-S.J0 (2 * S.m - τ)) ≤ 32 * Real.pi * S.m * S.Z ^ 2 + ε := by
    intro ε hε
    have hlim : Tendsto
        (fun τ : ℝ => Real.log (1 / τ) * (Lambda3D S.m S.Z (relKappa S.m (2 * S.m - τ)) - C_hi)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (32 * Real.pi * S.m * S.Z ^ 2)) := by
      have hden : Tendsto
          (fun τ : ℝ => (1 / (16 * Real.pi * S.m * S.Z ^ 2)) *
            (Real.log (1 / relKappa S.m (2 * S.m - τ)) / Real.log (1 / τ)) - C_hi / Real.log (1 / τ))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / (32 * Real.pi * S.m * S.Z ^ 2))) := by
        have h1 := hrat.const_mul (1 / (16 * Real.pi * S.m * S.Z ^ 2))
        have h2 : Tendsto (fun τ : ℝ => C_hi / Real.log (1 / τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_const_nhds.div_atTop hlog_top
        have hval : (1 / (16 * Real.pi * S.m * S.Z ^ 2)) * (1 / 2) - 0 =
            1 / (32 * Real.pi * S.m * S.Z ^ 2) := by ring
        have hsub := h1.sub h2; rwa [hval] at hsub
      have hinv := hden.inv₀ (by positivity [Real.pi_pos, S.hm, S.hZ])
      have hval2 : (1 / (32 * Real.pi * S.m * S.Z ^ 2))⁻¹ = 32 * Real.pi * S.m * S.Z ^ 2 := by
        rw [one_div, inv_inv]
      rw [hval2] at hinv
      refine hinv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ ⟨hτ0, hτ1⟩
      have hlogp : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
      unfold Lambda3D
      rw [← mul_div_assoc, ← sub_div, inv_div, div_eq_mul_inv, mul_comm]
    filter_upwards [hup, hlim.eventually (ge_mem_nhds (by linarith : 32 * Real.pi * S.m * S.Z ^ 2 < 32 * Real.pi * S.m * S.Z ^ 2 + ε)), Ioo_mem_nhdsGT zero_lt_one]
      with τ ⟨_, hJle⟩ hlg ⟨hτ0, hτ1⟩
    have hlogp : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
    exact le_trans (mul_le_mul_of_nonneg_left hJle hlogp.le) hlg
  intro ε hε
  have h1 := hbr_lb (16 * Real.pi * S.m * S.Z ^ 2) (by positivity [Real.pi_pos, S.hm, S.hZ]) hJ0_lb ε hε
  have h2 := hbr_ub (32 * Real.pi * S.m * S.Z ^ 2) (by positivity [Real.pi_pos, S.hm, S.hZ]) hJ0_ub ε hε
  have hv1 : (Real.pi / (64 * S.m * S.Z ^ 2)) * (16 * Real.pi * S.m * S.Z ^ 2) = Real.pi ^ 2 / 4 := by
    field_simp [S.hm.ne', S.hZ.ne']; ring
  have hv2 : (Real.pi / (64 * S.m * S.Z ^ 2)) * (32 * Real.pi * S.m * S.Z ^ 2) = Real.pi ^ 2 / 2 := by
    field_simp [S.hm.ne', S.hZ.ne']; ring
  rw [hv1] at h1
  rw [hv2] at h2
  filter_upwards [h1, h2] with κ hκ1 hκ2
  exact ⟨hκ1, hκ2⟩

/-- Exact limit deduction for Theorem 7.1(i):
If `log(1/τ) * (-S.J0(2m - τ)) → 32 π m Z²` as `τ → 0⁺` (from Section 7's ODE), then
`scat3DMean S.s0 κ → π² / 2` as `κ → 0⁺`! -/
theorem thm_6_8_exact_limit_from_J0 (S : Slow3DInputs)
    (hJ0_lim : Tendsto (fun τ : ℝ => Real.log (1 / τ) * (-S.J0 (2 * S.m - τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (32 * Real.pi * S.m * S.Z ^ 2))) :
    Tendsto (scat3DMean S.s0) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 2)) := by
  rcases thm_6_7_bridge_J0_to_scat3DMean S with ⟨hbr_lb, hbr_ub⟩
  have hlb : ∀ ε : ℝ, 0 < ε → ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      32 * Real.pi * S.m * S.Z ^ 2 - ε ≤ Real.log (1 / τ) * (-S.J0 (2 * S.m - τ)) :=
    fun ε hε => hJ0_lim.eventually (le_mem_nhds (by linarith))
  have hub : ∀ ε : ℝ, 0 < ε → ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      Real.log (1 / τ) * (-S.J0 (2 * S.m - τ)) ≤ 32 * Real.pi * S.m * S.Z ^ 2 + ε :=
    fun ε hε => hJ0_lim.eventually (ge_mem_nhds (by linarith))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hbr_lb (32 * Real.pi * S.m * S.Z ^ 2) (by positivity [Real.pi_pos, S.hm, S.hZ]) hlb (ε / 2) (by linarith)
  have h2 := hbr_ub (32 * Real.pi * S.m * S.Z ^ 2) (by positivity [Real.pi_pos, S.hm, S.hZ]) hub (ε / 2) (by linarith)
  have hv : (Real.pi / (64 * S.m * S.Z ^ 2)) * (32 * Real.pi * S.m * S.Z ^ 2) = Real.pi ^ 2 / 2 := by
    field_simp [S.hm.ne', S.hZ.ne']; ring
  rw [hv] at h1 h2
  filter_upwards [h1, h2] with κ hκ1 hκ2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end HardDiskScattering.Proofs
