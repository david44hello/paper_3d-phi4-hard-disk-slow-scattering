-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace HardDiskScattering.Proofs

open Filter Topology MeasureTheory

/-! ## Exact Analytic Integrals for Sections 5, 6, and 7 (ZERO External Assumptions) -/

/-- Exact 1D Green-function squared `L²`-norm (Eq. (7.5), `d = 1`):
`(2 π)⁻¹ ∫_{-∞}^{∞} ((k² + κ²)²)⁻¹ dk = 1 / (4 κ³) = greenNormSq 1 κ` for every `κ > 0`. -/
theorem integral_1d_green_norm_sq {κ : ℝ} (hκ : 0 < κ) :
    (2 * Real.pi)⁻¹ * ∫ k : ℝ, ((k ^ 2 + κ ^ 2) ^ 2)⁻¹ = greenNormSq 1 κ := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  -- Antiderivative `F(k) = (1 / (2 κ²)) * (k / (k² + κ²) + (1 / κ) * arctan (k / κ))`.
  let F : ℝ → ℝ := fun k =>
    (1 / (2 * κ ^ 2)) * (k / (k ^ 2 + κ ^ 2) + (1 / κ) * Real.arctan (k / κ))
  have hderiv : ∀ k : ℝ, HasDerivAt F (((k ^ 2 + κ ^ 2) ^ 2)⁻¹) k := by
    intro k
    have hden : k ^ 2 + κ ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => x / (x ^ 2 + κ ^ 2))
        ((1 * (k ^ 2 + κ ^ 2) - k * (2 * k)) / (k ^ 2 + κ ^ 2) ^ 2) k := by
      have hnum : HasDerivAt (fun x : ℝ => x) 1 k := hasDerivAt_id k
      have hbot : HasDerivAt (fun x : ℝ => x ^ 2 + κ ^ 2) (2 * k) k := by
        simpa using ((hasDerivAt_pow 2 k).add_const (κ ^ 2))
      exact hnum.div hbot hden
    have hd2 : HasDerivAt (fun x : ℝ => (1 / κ) * Real.arctan (x / κ))
        ((1 / κ) * (1 / (1 + (k / κ) ^ 2) * (1 / κ))) k := by
      have hdiv : HasDerivAt (fun x : ℝ => x / κ) (1 / κ) k := (hasDerivAt_id k).div_const κ
      have hcomp : HasDerivAt (fun x : ℝ => Real.arctan (x / κ)) (1 / (1 + (k / κ) ^ 2) * (1 / κ)) k :=
        by simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (k / κ)).comp k hdiv
      exact hcomp.const_mul (1 / κ)
    have hsum := (hd1.add hd2).const_mul (1 / (2 * κ ^ 2))
    convert hsum using 1
    field_simp [hκ.ne', hden]
    ring
  -- Integrability of `((k² + κ²)²)⁻¹` on `ℝ`: dominated by `(κ² * (k² + κ²))⁻¹`!
  have hint : Integrable (fun k : ℝ => ((k ^ 2 + κ ^ 2) ^ 2)⁻¹) volume := by
    have hbase : Integrable (fun k : ℝ => (1 + (k / κ) ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      simpa [div_eq_mul_inv] using h1.comp_mul_right' (inv_ne_zero hκ.ne')
    have hdom : Integrable (fun k : ℝ => (κ ^ 4)⁻¹ * (1 + (k / κ) ^ 2)⁻¹) volume :=
      hbase.const_mul _
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun k => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hpos : 0 < k ^ 2 + κ ^ 2 := by positivity
    have hrewrite : (κ ^ 4)⁻¹ * (1 + (k / κ) ^ 2)⁻¹ = (κ ^ 2 * (k ^ 2 + κ ^ 2))⁻¹ := by
      field_simp [hκ.ne', hpos.ne']
      ring
    rw [hrewrite]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg k, hκ2])
  -- Limits at `±∞`: `k / (k² + κ²) → 0` and `arctan(k/κ) → ± π/2`.
  have hrat_top : Tendsto (fun k : ℝ => k / (k ^ 2 + κ ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have : k * (k ^ 2 + κ ^ 2)⁻¹ ≤ k * (k ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hk) (by linarith [hκ2])) hk.le
    calc
      k = k * 1 := (mul_one k).symm
      _ ≤ k⁻¹ * (k ^ 2 + κ ^ 2) := by
        have : k⁻¹ * (k ^ 2 + κ ^ 2) = k + k⁻¹ * κ ^ 2 := by field_simp [hk.ne']
        rw [this]; linarith [mul_nonneg (inv_pos.mpr hk).le hκ2.le]
  have hrat_bot : Tendsto (fun k : ℝ => k / (k ^ 2 + κ ^ 2)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ => (-k) / ((-k) ^ 2 + κ ^ 2)) atBot (𝓝 0) :=
      hrat_top.comp tendsto_neg_atBot_atTop
    have h2 : (fun k : ℝ => (-k) / ((-k) ^ 2 + κ ^ 2)) = fun k => -(k / (k ^ 2 + κ ^ 2)) := by
      ext k; simp [neg_div]
    have h3 : Tendsto (fun k : ℝ => -(k / (k ^ 2 + κ ^ 2))) atBot (𝓝 0) := h2 ▸ h1
    simpa using h3.neg
  have harc_top : Tendsto (fun k : ℝ => Real.arctan (k / κ)) atTop (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto (fun k : ℝ => k / κ) atTop atTop :=
      Tendsto.atTop_div_const hκ tendsto_id
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  have harc_bot : Tendsto (fun k : ℝ => Real.arctan (k / κ)) atBot (𝓝 (-(Real.pi / 2))) := by
    have h1 : Tendsto (fun k : ℝ => k / κ) atBot atBot :=
      Tendsto.atBot_div_const hκ tendsto_id
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
  have hF_top : Tendsto F atTop (𝓝 ((1 / (2 * κ ^ 2)) * (0 + (1 / κ) * (Real.pi / 2)))) :=
    (hrat_top.add (harc_top.const_mul (1 / κ))).const_mul (1 / (2 * κ ^ 2))
  have hF_bot : Tendsto F atBot (𝓝 ((1 / (2 * κ ^ 2)) * (0 + (1 / κ) * (-(Real.pi / 2))))) :=
    (hrat_bot.add (harc_bot.const_mul (1 / κ))).const_mul (1 / (2 * κ ^ 2))
  have hval := integral_of_hasDerivAt_of_tendsto hderiv hint hF_bot hF_top
  rw [hval]
  unfold greenNormSq
  simp only [↓reduceIte]
  field_simp [Real.pi_ne_zero, hκ.ne']
  ring

/-- Exact 2D Green-function squared `L²`-norm (Eq. (7.5), `d = 2`):
`(2 π)⁻¹ ^ 2 * ∫ k : Vec2, ((‖k‖² + κ²)²)⁻¹ dk = 1 / (4 π κ²) = greenNormSq 2 κ` for `κ > 0`. -/
theorem integral_2d_green_norm_sq {κ : ℝ} (hκ : 0 < κ) :
    (2 * Real.pi)⁻¹ ^ 2 * ∫ k : Vec2, ((‖k‖ ^ 2 + κ ^ 2) ^ 2)⁻¹ = greenNormSq 2 κ := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  -- Step 1: Identify `Vec2` with `ℝ × ℝ` via measure-preserving equivalence.
  let e1 : Vec2 ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e2 : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hmp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_ofLp (Fin 2)
  have hmp2 : MeasurePreserving e2 volume volume := volume_preserving_finTwoArrow ℝ
  have hmp : MeasurePreserving (e1.trans e2) volume volume := hmp2.comp hmp1
  have hnorm_sq : ∀ k : Vec2,
      ‖k‖ ^ 2 = ((e1.trans e2) k).1 ^ 2 + ((e1.trans e2) k).2 ^ 2 := by
    intro k
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e1, e2, Real.norm_eq_abs]
  have heq_prod :
      (∫ k : Vec2, ((‖k‖ ^ 2 + κ ^ 2) ^ 2)⁻¹) =
        ∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2 + κ ^ 2) ^ 2)⁻¹ := by
    rw [← hmp.integral_comp']
    congr 1
    ext k
    rw [hnorm_sq k]
  rw [heq_prod]
  -- Step 2: 2D polar coordinates via `integral_comp_polarCoord_symm`!
  rw [← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := polarCoord_target
  rw [htarget]
  have hsimp_polar :
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • ((((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + κ ^ 2) ^ 2)⁻¹)) =
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * ((p.1 ^ 2 + κ ^ 2) ^ 2)⁻¹) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p _
    simp only [polarCoord_symm_apply, smul_eq_mul]
    congr 3
    have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq p.2
      nlinarith
    linarith
  rw [hsimp_polar]
  -- Factor product integral on `Ioi 0 ×ˢ Ioc (-π) π`.
  have hprod :
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * ((p.1 ^ 2 + κ ^ 2) ^ 2)⁻¹) =
      (∫ r in Set.Ioi (0 : ℝ), r * ((r ^ 2 + κ ^ 2) ^ 2)⁻¹) *
        (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun r : ℝ => r * ((r ^ 2 + κ ^ 2) ^ 2)⁻¹)
      (g := fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
    simpa using h1
  rw [hprod]
  -- Radial integral: `d/dr [-(1/2) (r² + κ²)⁻¹] = r / (r² + κ²)²`.
  have hrad_deriv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2 + κ ^ 2)⁻¹)
        (r * ((r ^ 2 + κ ^ 2) ^ 2)⁻¹) r := by
    intro r _
    have hden : r ^ 2 + κ ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 + κ ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (κ ^ 2)
    have hd2 := (hd1.inv hden).const_mul (-(1 / 2 : ℝ))
    convert hd2 using 1
    field_simp [hden]
  have hrad_int : IntegrableOn (fun r : ℝ => r * ((r ^ 2 + κ ^ 2) ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) volume := by
    -- Compare with `1 / (κ * (r² + κ²))`: since `r ≤ (r² + κ²) / (2 κ)`,
    -- `r / (r² + κ²)² ≤ 1 / (2 κ (r² + κ²))`!
    have hbase : Integrable (fun r : ℝ => (1 + (r / κ) ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      simpa [div_eq_mul_inv] using h1.comp_mul_right' (inv_ne_zero hκ.ne')
    have hdom : IntegrableOn (fun r : ℝ => (2 * κ ^ 3)⁻¹ * (1 + (r / κ) ^ 2)⁻¹)
        (Set.Ioi (0 : ℝ)) volume := (hbase.const_mul _).integrableOn
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Set.mem_Ioi] at hr
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hpos : 0 < r ^ 2 + κ ^ 2 := by positivity
    have hrw : (2 * κ ^ 3)⁻¹ * (1 + (r / κ) ^ 2)⁻¹ = (2 * κ * (r ^ 2 + κ ^ 2))⁻¹ := by
      field_simp [hκ.ne', hpos.ne']; ring
    rw [hrw]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h2 : 2 * κ * r ≤ r ^ 2 + κ ^ 2 := by nlinarith [sq_nonneg (r - κ)]
    have h3 : (2 * κ * (r ^ 2 + κ ^ 2))⁻¹ * (r ^ 2 + κ ^ 2) ^ 2 = (r ^ 2 + κ ^ 2) / (2 * κ) := by
      field_simp [hκ.ne', hpos.ne']
    rw [h3]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hrad_top : Tendsto (fun r : ℝ => -(1 / 2 : ℝ) * (r ^ 2 + κ ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ 2 + κ ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun r : ℝ => (r ^ 2 + κ ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa using h2.const_mul (-(1 / 2 : ℝ))
  have hrad_val :
      (∫ r in Set.Ioi (0 : ℝ), r * ((r ^ 2 + κ ^ 2) ^ 2)⁻¹) =
        0 - (-(1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + κ ^ 2)⁻¹) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hrad_deriv hrad_int hrad_top
  have hang_val : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [hrad_val, hang_val]
  unfold greenNormSq
  simp only [OfNat.ofNat_ne_one, ↓reduceIte]
  field_simp [Real.pi_ne_zero, hκ.ne']
  ring

/-- Exact 1D Herglotz partial-fraction integral (Section 6 Step 4):
For `m > 0`, `r' > 0`, `0 < τ < min r' (2 m)`,
`∫_0^{r'} ((2m + ε)(ε + τ))⁻¹ dε = (1 / (2m - τ)) * log(((r' + τ) * (2m)) / (τ * (2m + r')))`. -/
theorem herglotz_1d_integral_exact {m r' τ : ℝ} (hm : 0 < m) (hr' : 0 < r')
    (hτ0 : 0 < τ) (hτ2m : τ < 2 * m) :
    (∫ ε in Set.Ioo (0 : ℝ) r', 1 / ((2 * m + ε) * (ε + τ))) =
      (1 / (2 * m - τ)) * Real.log (((r' + τ) * (2 * m)) / (τ * (2 * m + r'))) := by
  have h2m_sub : 0 < 2 * m - τ := sub_pos.mpr hτ2m
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr'.le]
  let F : ℝ → ℝ := fun ε => (1 / (2 * m - τ)) * (Real.log (ε + τ) - Real.log (2 * m + ε))
  have hderiv : ∀ ε ∈ Set.uIcc (0 : ℝ) r',
      HasDerivAt F (1 / ((2 * m + ε) * (ε + τ))) ε := by
    intro ε hε
    rw [Set.uIcc_of_le hr'.le] at hε
    have h1 : 0 < ε + τ := by linarith [hε.1]
    have h2 : 0 < 2 * m + ε := by linarith [hε.1]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (x + τ)) ((ε + τ)⁻¹) ε := by
      simpa using ((hasDerivAt_id ε).add_const τ).log h1.ne'
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (2 * m + x)) ((2 * m + ε)⁻¹) ε := by
      simpa using ((hasDerivAt_id ε).const_add (2 * m)).log h2.ne'
    have hsub := (hd1.sub hd2).const_mul (1 / (2 * m - τ))
    convert hsub using 1
    field_simp [h2m_sub.ne', h1.ne', h2.ne']
    ring
  have hint : IntervalIntegrable (fun ε : ℝ => 1 / ((2 * m + ε) * (ε + τ))) volume 0 r' := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr'.le]
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro ε hε
    have h1 : 0 < 2 * m + ε := by linarith [hε.1]
    have h2 : 0 < ε + τ := by linarith [hε.1]
    exact (mul_pos h1 h2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hlog1 : Real.log (r' + τ) - Real.log (2 * m + r') - (Real.log (0 + τ) - Real.log (2 * m + 0)) =
      Real.log (((r' + τ) * (2 * m)) / (τ * (2 * m + r'))) := by
    rw [zero_add, add_zero]
    have h1 : (r' + τ) * (2 * m) ≠ 0 := by positivity
    have h2 : τ * (2 * m + r') ≠ 0 := by positivity
    rw [Real.log_div h1 h2, Real.log_mul (by positivity : r' + τ ≠ 0) (by positivity : 2 * m ≠ 0),
        Real.log_mul hτ0.ne' (by positivity : 2 * m + r' ≠ 0)]
    ring
  rw [← mul_sub, hlog1]

/-- Exact 3D Yukawa bubble integral (Section 6 Step 4):
For `m > 0` and `0 < z < 2 m`,
`yukawaBubble3D m z = ∫_{ℝ³} exp(z x₀ - 2 m ‖x‖) / ‖x‖² dx = (2 π / z) log((2 m + z) / (2 m - z))`. -/
theorem yukawaBubble3D_eq {m z : ℝ} (hm : 0 < m) (hz0 : 0 < z) (hz2 : z < 2 * m) :
    yukawaBubble3D m z = (2 * Real.pi / z) * Real.log ((2 * m + z) / (2 * m - z)) := by
  -- Step 1: Identify `Vec3` with `ℝ × (ℝ × ℝ)` via measure-preserving equivalence.
  let e1 : Vec3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow
  let e : Vec3 ≃ᵐ (ℝ × (ℝ × ℝ)) := (e1.trans e2).trans e3
  have hmp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hmp2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp3 : MeasurePreserving e3 volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have hmp : MeasurePreserving e volume volume := hmp3.comp (hmp2.comp hmp1)
  have hcoords : ∀ x : Vec3,
      x 0 = (e x).1 ∧ ‖x‖ ^ 2 = (e x).1 ^ 2 + (e x).2.1 ^ 2 + (e x).2.2 ^ 2 := by
    intro x
    constructor
    · rfl
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 =
        x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2
      rfl
  unfold yukawaBubble3D
  have hrew1 :
      (∫ x : Vec3, Real.exp (z * x 0 - 2 * m * ‖x‖) / ‖x‖ ^ 2) =
      ∫ p : ℝ × (ℝ × ℝ),
        Real.exp (z * p.1 - 2 * m * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
          (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
    rw [← hmp.integral_comp']
    congr 1; ext x
    rcases hcoords x with ⟨h0, hnsq⟩
    have hnorm : ‖x‖ = Real.sqrt ((e x).1 ^ 2 + (e x).2.1 ^ 2 + (e x).2.2 ^ 2) := by
      rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
    rw [h0, hnsq, hnorm]
  rw [hrew1]
  -- Step 2: Prove integrability of the nonnegative integrand on `ℝ × (ℝ × ℝ)` via Tonelli (`lintegral`)!
  -- Using `integral_eq_lintegral_of_nonneg_ae` avoids ALL intermediate Bochner integrability checks
  -- until the very end when the exact `lintegral` value is finite!
  have hmeas_g : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      Real.exp (z * p.1 - 2 * m * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
        (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) := by fun_prop
  have hnn_g : ∀ p : ℝ × (ℝ × ℝ),
      0 ≤ Real.exp (z * p.1 - 2 * m * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
        (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := fun p => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn_g) hmeas_g.aestronglyMeasurable]
  -- Compute the `lintegral` via Tonelli + two applications of `lintegral_comp_polarCoord_symm`!
  rw [show (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume from rfl, lintegral_prod _ hmeas_g.ennreal_ofReal.aemeasurable]
  -- Inner `lintegral` over `(x₁, x₂) : ℝ × ℝ` via 2D polar coordinates:
  have hinner : ∀ x0 : ℝ,
      (∫⁻ y : ℝ × ℝ,
        ENNReal.ofReal
          (Real.exp (z * x0 - 2 * m * Real.sqrt (x0 ^ 2 + y.1 ^ 2 + y.2 ^ 2)) /
            (x0 ^ 2 + y.1 ^ 2 + y.2 ^ 2))) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r1 in Set.Ioi (0 : ℝ),
          ENNReal.ofReal
            (r1 * (Real.exp (z * x0 - 2 * m * Real.sqrt (x0 ^ 2 + r1 ^ 2)) /
              (x0 ^ 2 + r1 ^ 2))) := by
    intro x0
    rw [← lintegral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := polarCoord_target
    rw [htarget]
    have hcongr :
        (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 •
            ENNReal.ofReal
              (Real.exp (z * x0 - 2 * m *
                Real.sqrt (x0 ^ 2 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) /
                (x0 ^ 2 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))) =
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal
            (p.1 * (Real.exp (z * x0 - 2 * m * Real.sqrt (x0 ^ 2 + p.1 ^ 2)) /
              (x0 ^ 2 + p.1 ^ 2))) := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simp only [polarCoord_symm_apply, smul_eq_mul]
      have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq p.2; nlinarith
      have hsum : x0 ^ 2 + (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = x0 ^ 2 + p.1 ^ 2 := by
        linarith
      rw [hsum, ← ENNReal.ofReal_mul hp.1.le]
    rw [hcongr, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict, lintegral_prod]
    · simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have hpi : ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
        congr 1; ring
      rw [hpi, lintegral_mul_const _ (by fun_prop), mul_comm]
    · exact (by fun_prop : Measurable _).aemeasurable
  simp_rw [hinner]
  rw [lintegral_const_mul _ (by fun_prop)]
  -- Second polar coordinate transform on `(x0, r1) ∈ ℝ × (0, ∞)`!
  have hprod2 :
      (∫⁻ x0 : ℝ, ∫⁻ r1 in Set.Ioi (0 : ℝ),
        ENNReal.ofReal
          (r1 * (Real.exp (z * x0 - 2 * m * Real.sqrt (x0 ^ 2 + r1 ^ 2)) /
            (x0 ^ 2 + r1 ^ 2)))) =
      ∫⁻ q : ℝ × ℝ,
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun q : ℝ × ℝ =>
            ENNReal.ofReal
              (q.2 * (Real.exp (z * q.1 - 2 * m * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) /
                (q.1 ^ 2 + q.2 ^ 2)))) q := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        lintegral_indicator (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi),
        ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ (by fun_prop)]
  rw [hprod2, ← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := polarCoord_target
  rw [htarget]
  -- On `Ioi 0 ×ˢ Ioc (-π) π`, `R * sin θ > 0 ↔ θ ∈ Ioo 0 π`!
  have hcongr2 :
      (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 •
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
            (fun q : ℝ × ℝ =>
              ENNReal.ofReal
                (q.2 * (Real.exp (z * q.1 - 2 * m * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) /
                  (q.1 ^ 2 + q.2 ^ 2)))) (polarCoord.symm p)) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin p.2 * Real.exp (-((2 * m - z * Real.cos p.2) * p.1))) := by
    have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi ⊆
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      intro p hp
      exact ⟨hp.1, ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩⟩
    conv_rhs => rw [← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p ⟨hR, hθ_lo, hθ_hi⟩
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hθ0 : 0 < p.2 ∧ p.2 < Real.pi
    · have hsin : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2
      have hmem1 : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
        ⟨trivial, mul_pos hR hsin⟩
      have hmem2 : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi := ⟨hR, hθ0⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
      have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq p.2; nlinarith
      rw [hcs, Real.sqrt_sq hR.le, ← ENNReal.ofReal_mul hR.le]
      congr 1
      have hRne : p.1 ≠ 0 := hR.ne'
      field_simp [hRne]
      ring_nf
    · have hnot2 : p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi := fun h => hθ0 h.2
      have hsin_le : Real.sin p.2 ≤ 0 := by
        have hle0 : p.2 ≤ 0 := by
          by_contra hgt
          exact hθ0 ⟨lt_of_not_ge hgt, hθ_hi⟩
        have hneg : 0 ≤ -p.2 ∧ -p.2 ≤ Real.pi := ⟨by linarith, by linarith⟩
        have := Real.sin_nonneg_of_nonneg_of_le_pi hneg.1 hneg.2
        rw [Real.sin_neg] at this
        linarith
      have hnot1 : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∉ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi, not_lt]
        exact mul_nonpos_of_nonneg_of_nonpos hR.le hsin_le
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, mul_zero]
  rw [hcongr2, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict, lintegral_prod_symm _ (by fun_prop)]
  -- For each `θ ∈ (0, π)`, compute `∫⁻ R in Ioi 0, ofReal (sin θ * exp(-(2m - z cos θ) R))`!
  have hradial : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (∫⁻ R in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.sin θ * Real.exp (-((2 * m - z * Real.cos θ) * R)))) =
      ENNReal.ofReal (Real.sin θ / (2 * m - z * Real.cos θ)) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hα : 0 < 2 * m - z * Real.cos θ := by
      have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
      nlinarith
    have hderiv : ∀ R ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun r : ℝ => -(Real.sin θ / (2 * m - z * Real.cos θ)) *
            Real.exp (-((2 * m - z * Real.cos θ) * r)))
          (Real.sin θ * Real.exp (-((2 * m - z * Real.cos θ) * R))) R := by
      intro R _
      have hd1 : HasDerivAt (fun r : ℝ => -((2 * m - z * Real.cos θ) * r))
          (-(2 * m - z * Real.cos θ)) R := by
        have h0 : HasDerivAt (fun r : ℝ => (-(2 * m - z * Real.cos θ)) * r)
            (-(2 * m - z * Real.cos θ)) R := by
          simpa using (hasDerivAt_id R).const_mul (-(2 * m - z * Real.cos θ))
        have heq : (fun r : ℝ => (-(2 * m - z * Real.cos θ)) * r) =
            fun r => -((2 * m - z * Real.cos θ) * r) := by ext r; ring
        exact heq ▸ h0
      have hd2 := (hd1.exp).const_mul (-(Real.sin θ / (2 * m - z * Real.cos θ)))
      convert hd2 using 1
      field_simp [hα.ne']
    have hintR : IntegrableOn
        (fun R : ℝ => Real.sin θ * Real.exp (-((2 * m - z * Real.cos θ) * R)))
        (Set.Ioi (0 : ℝ)) volume := by
      have h1 := integrableOn_exp_mul_Ioi (a := -(2 * m - z * Real.cos θ)) (by linarith) 0
      have h2 := h1.const_mul (Real.sin θ)
      have heq : (fun R : ℝ => Real.sin θ * Real.exp (-(2 * m - z * Real.cos θ) * R)) =
          fun R => Real.sin θ * Real.exp (-((2 * m - z * Real.cos θ) * R)) := by
        ext R; rw [neg_mul]
      exact heq ▸ h2
    have htop : Tendsto
        (fun r : ℝ => -(Real.sin θ / (2 * m - z * Real.cos θ)) *
          Real.exp (-((2 * m - z * Real.cos θ) * r))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => -((2 * m - z * Real.cos θ) * r)) atTop atBot := by
        have := tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hα tendsto_id)
        simpa [Function.comp_def] using this
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(Real.sin θ / (2 * m - z * Real.cos θ)))
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintR htop
    have hval' : (∫ R in Set.Ioi (0 : ℝ),
        Real.sin θ * Real.exp (-((2 * m - z * Real.cos θ) * R))) =
        Real.sin θ / (2 * m - z * Real.cos θ) := by
      simpa using hval
    rw [← ofReal_integral_eq_lintegral_ofReal hintR
      (Eventually.of_forall fun R => mul_nonneg hsin.le (Real.exp_nonneg _)), hval']
  rw [setLIntegral_congr_fun measurableSet_Ioo hradial]
  -- Now evaluate the 1D `θ`-integral `∫_0^π sin θ / (2 m - z cos θ) dθ = (1/z) log((2m+z)/(2m-z))`!
  have hθ_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => (1 / z) * Real.log (2 * m - z * Real.cos t))
        (Real.sin θ / (2 * m - z * Real.cos θ)) θ := by
    intro θ _
    have hpos : 0 < 2 * m - z * Real.cos θ := by
      have := Real.cos_le_one θ; nlinarith
    have hd1 : HasDerivAt (fun t : ℝ => 2 * m - z * Real.cos t) (z * Real.sin θ) θ := by
      have hc := (Real.hasDerivAt_cos θ).const_mul z
      have hsub := hc.const_sub (2 * m)
      simpa using hsub
    have hd2 := (hd1.log hpos.ne').const_mul (1 / z)
    convert hd2 using 1
    field_simp [hz0.ne', hpos.ne']
  have hθ_int_iv : IntervalIntegrable (fun θ : ℝ => Real.sin θ / (2 * m - z * Real.cos θ))
      volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro θ _
    have := Real.cos_le_one θ; nlinarith
  have hθ_int : IntegrableOn (fun θ : ℝ => Real.sin θ / (2 * m - z * Real.cos θ))
      (Set.Ioo (0 : ℝ) Real.pi) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    exact hθ_int_iv
  have hθ_val :
      (∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sin θ / (2 * m - z * Real.cos θ)) =
        (1 / z) * Real.log ((2 * m + z) / (2 * m - z)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hθ_deriv hθ_int_iv]
    rw [Real.cos_pi, Real.cos_zero, mul_neg_one, sub_neg_eq_add, mul_one, ← mul_sub,
        ← Real.log_div (by linarith) (by linarith)]
  rw [← ofReal_integral_eq_lintegral_ofReal hθ_int]
  · rw [hθ_val, ← ENNReal.ofReal_mul (by positivity [Real.pi_pos]), ENNReal.toReal_ofReal]
    · ring
    · have hlog_nn : 0 ≤ Real.log ((2 * m + z) / (2 * m - z)) := by
        apply Real.log_nonneg
        rw [one_le_div (by linarith)]
        linarith
      positivity [Real.pi_pos]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hpos : 0 < 2 * m - z * Real.cos θ := by have := Real.cos_le_one θ; nlinarith
    exact div_nonneg hsin.le hpos.le

/-- Exact 2D Feynman-parameter bubble integral (Section 5.3 Step 5):
For every `m > 0` and `0 < z < 2m`,
`bubble2DExact m z = (1 / (2 π z κ)) * arctan(z / (2 κ))` where `κ = relKappa m z`. -/
theorem bubble2DExact_eq {m z : ℝ} (hm : 0 < m) (hz0 : 0 < z) (hz2 : z < 2 * m) :
    bubble2DExact m z =
      (1 / (2 * Real.pi * z * relKappa m z)) * Real.arctan (z / (2 * relKappa m z)) := by
  set κ := relKappa m z
  have hκ2_pos : 0 < m ^ 2 - z ^ 2 / 4 := by nlinarith
  have hκ : 0 < κ := Real.sqrt_pos.mpr hκ2_pos
  have hκsq : κ ^ 2 = m ^ 2 - z ^ 2 / 4 := Real.sq_sqrt hκ2_pos.le
  have hden_eq : ∀ t : ℝ, m ^ 2 - t * (1 - t) * z ^ 2 = κ ^ 2 + (z * (t - 1 / 2)) ^ 2 := by
    intro t; rw [hκsq]; ring
  have hden_pos : ∀ t : ℝ, 0 < m ^ 2 - t * (1 - t) * z ^ 2 := by
    intro t; rw [hden_eq t]; positivity
  let F : ℝ → ℝ := fun t => (1 / (z * κ)) * Real.arctan ((z * (t - 1 / 2)) / κ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((m ^ 2 - t * (1 - t) * z ^ 2)⁻¹) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (z * (x - 1 / 2)) / κ) (z / κ) t := by
      have ha : HasDerivAt (fun x : ℝ => x - (1 / 2 : ℝ)) 1 t := (hasDerivAt_id t).sub_const _
      have hb := ha.const_mul z
      simpa using hb.div_const κ
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan ((z * (x - 1 / 2)) / κ))
        (1 / (1 + ((z * (t - 1 / 2)) / κ) ^ 2) * (z / κ)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan _).comp t h1
    have h3 := h2.const_mul (1 / (z * κ))
    convert h3 using 1
    rw [hden_eq t]
    have hd1 : 0 < κ ^ 2 + (z * (t - 1 / 2)) ^ 2 := by positivity
    have hd2 : 0 < 1 + ((z * (t - 1 / 2)) / κ) ^ 2 := by positivity
    field_simp [hz0.ne', hκ.ne', hd1.ne', hd2.ne']
  have hint_iv : IntervalIntegrable (fun t : ℝ => (m ^ 2 - t * (1 - t) * z ^ 2)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.inv₀ (by fun_prop) (fun t _ => (hden_pos t).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  unfold bubble2DExact
  rw [hftc]
  dsimp [F]
  have h1 : (z * ((1 : ℝ) - 1 / 2)) / κ = z / (2 * κ) := by ring
  have h0 : (z * ((0 : ℝ) - 1 / 2)) / κ = -(z / (2 * κ)) := by ring
  rw [h1, h0, Real.arctan_neg]
  field_simp [Real.pi_ne_zero, hz0.ne', hκ.ne']
  ring

end HardDiskScattering.Proofs
