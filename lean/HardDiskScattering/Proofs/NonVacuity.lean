-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
import HardDiskScattering.Proofs.Integrals
import HardDiskScattering.Proofs.Sec4Scatter3D
import HardDiskScattering.Proofs.Sec6Slow3D
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace HardDiskScattering.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Non-Vacuity Witnesses (Joint Consistency of ALL 13 Input Structures)

Every single one of the thirteen input structures in `HardDiskScattering.Defs.Core` —
`DecayInputs`, `MarkovSlabData`, `SourceLimitInputs`, `StrictSignInputs`, `Scattering3DInputs`,
`PairCumulantData`, `BackTowerData`, `LooseFamilyData`, `TwoDimInputs`, `Slow3DInputs`,
`SharpLimitInputs` (in both `d_sp = 1` and `d_sp = 2`), `TwoDimFullSystem`, and
`HardDisk3DSystem` — is inhabited below by an explicit, kernel-checked concrete mathematical
witness!

In particular:
- `witnessStrictSignInputs` uses the genuine Bochner integral `laplace4_3D` on `(ℝ³)³` for an
  explicit exponentially decaying negative cumulant `U_j`.
- `witnessTwoDimFullSystem` inhabits `TwoDimFullSystem ℂ (L2Ioo 1)` with the continuous-spectrum
  multiplication resolvent `(H_0 - z)⁻¹ = (2 + t - z)⁻¹` on `L²(0, 1)`, spectral density
  `ρ₁(t) = (16 / π) √t`, and exact 2D hard-core phase `s(k) = -1`.
- `witnessHardDisk3DSystem` inhabits `HardDisk3DSystem ℂ (L2Ioo (1 / 4))` with the same
  continuous-spectrum multiplication resolvent on `L²(0, 1/4)`, exact logarithmic hard-disk
  spectral density `ρ₂(ε) = 32 π / ((log(1/ε) + 10)² + π²)`, exact unitary boundary amplitude
  `J_0_bv(2 + ε) = 32 π (-(log(1/ε) + 10) + i π) / ((log(1/ε) + 10)² + π²)`, and matching
  Stieltjes amplitude `J_0_holo(z) = -c₀ + ∫_0^{1/4} ρ₂(ε) / (2 + ε - z) dε`. -/

/-! ### Part 1: Basic Witnesses (`DecayInputs` through `LooseFamilyData`) -/

/-- Witness for `DecayInputs d_sp ℂ` (`m = 1`, `mBar = 5/2`, `vac = 1`, `flip = id`, `jVec = 0`). -/
noncomputable def witnessDecayInputs (d_sp : ℕ) : DecayInputs d_sp ℂ where
  m := 1
  hm := zero_lt_one
  mBar := 5 / 2
  hmBar_lo := by norm_num
  hmBar_hi := by norm_num
  oddMasses := ∅
  hoddMasses := by intro s hs; exact absurd hs (Finset.notMem_empty s)
  vac := 1
  hvac_norm := by simp
  flip := ContinuousLinearMap.id ℂ ℂ
  hflip_sq := fun _ => rfl
  hflip_vac := rfl
  hflip_norm := fun _ => rfl
  semigroup := fun _ => ContinuousLinearMap.id ℂ ℂ
  hsemi_zero := rfl
  hsemi_add := fun _ _ _ _ => rfl
  hsemi_contr := fun _ _ _ => le_rfl
  hsemi_symm := fun _ _ _ _ => rfl
  hsemi_flip := fun _ _ _ => rfl
  hsemi_vac := fun _ _ => rfl
  heven_gap := by
    intro t _ w _ hw0
    have hw : w = 0 := by simpa using hw0
    simp [hw]
  specMeasure := 0
  hspec_finite := inferInstance
  hspec_support := by simp
  hspec_gap := by simp
  jVec := 0
  hjVec_odd := by simp
  hjVec_spec := fun _ _ => by simp
  hjVec_spec_int := fun _ _ => integrable_zero_measure
  covJ := fun _ _ => 0
  hcovJ_symm := fun _ _ => rfl
  hcovJ_refl := fun _ _ _ => by simp
  C_cov0 := 0
  hC_cov0 := le_rfl
  hcovJ_short := fun _ _ _ => by simp
  E4 := fun _ => 0
  pExp := 2
  hpExp := by norm_num
  C_mom := 1
  hC_mom := zero_lt_one
  E4_clip := fun _ _ _ => 0
  covJ_clip := fun _ _ _ => 0
  hE4_clip_err := fun _ _ _ _ _ _ _ => by simp [Real.exp_nonneg]
  hcovJ_clip_err := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Real.exp_nonneg]
  hE4_unif := fun _ => by simp
  hMarkov_no_g2 := fun _ _ _ _ _ _ _ _ =>
    ⟨0, 0, 0, by simp, by simp, fun _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ => by simp; positivity, by simp⟩
  hMarkov_with_g2 := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨0, 0, 0, 0, by simp, by simp, fun _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ => by simp; positivity, fun _ => by simp; positivity, by simp⟩

/-- Witness for `MarkovSlabData ℂ`. -/
noncomputable def witnessMarkovSlabData : MarkovSlabData ℂ where
  semigroup := fun _ => ContinuousLinearMap.id ℂ ℂ
  slabExpect := fun n gaps B u v => inner ℂ u (slabChainOp (fun _ => ContinuousLinearMap.id ℂ ℂ) n gaps B v)
  hstep_zero := fun _ _ _ => rfl
  hstep_succ := fun _ _ _ _ _ => rfl

/-- Witness for `SourceLimitInputs ℂ ℂ`. -/
noncomputable def witnessSourceLimitInputs : SourceLimitInputs ℂ ℂ where
  m := 1
  hm := zero_lt_one
  mSharp := 2
  hmSharp := by norm_num
  Ω_plus := ContinuousLinearMap.id ℂ ℂ
  Ω_minus := ContinuousLinearMap.id ℂ ℂ
  Θ_H := id
  Θ_Γ := id
  hΘ_H_inv := fun _ => rfl
  hΘ_H_dist := fun _ _ => rfl
  hΘ_intertwine := fun _ => rfl
  Eta := Unit
  etaNorm := fun _ => 0
  etaConj := fun _ => ()
  etaSub := fun _ _ => ()
  isGevrey := fun _ => True
  heta_dense := fun _ _ hε => ⟨(), trivial, hε⟩
  Prof := Unit
  profNat := fun _ => ()
  evolvedVec := fun _ _ _ _ => 0
  asymptState := fun _ _ _ => 0
  C_unif := fun _ _ => 0
  hC_unif := fun _ _ => le_rfl
  hevolved_lip := fun _ _ _ _ _ => by simp
  hasympt_lip := fun _ _ _ _ => by simp
  hΘ_evolved := fun _ _ _ _ => rfl
  hΘ_asympt := fun _ _ _ => rfl
  rawProdVec := fun _ _ _ _ => 0
  energyVec := fun _ _ _ _ => 0
  largeProdVec := fun _ _ _ _ => 0
  hstep2_H2 := fun _ _ _ _ => by simp
  hstep3_intertwine := fun _ _ _ _ => by simp
  hstep4_compare := fun _ _ _ _ => by simp
  hstep4_lem520 := fun _ _ _ _ => by simp

/-- Explicit negative exponentially decaying cumulant for `witnessStrictSignInputs`. -/
noncomputable def strictWitUj (x : Fin 4 → Vec3) : ℝ :=
  -Real.exp (-(10 * (‖x 0 - x 3‖ + ‖x 1 - x 3‖ + ‖x 2 - x 3‖)))

lemma strictWit_laplace_pos_and_lim {z : ℝ} {e : Vec2}
    (hz0 : 0 < z) (hz2 : z < 2 * (1 : ℝ)) (he : ‖e‖ = 1) :
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      0 < -(1 / 2 : ℝ) * laplace4_3D strictWitUj (fun i => r • scatMomenta3D 1 z e i)) ∧
    Tendsto
      (fun r : ℝ => -(1 / 2 : ℝ) * laplace4_3D strictWitUj (fun i => r • scatMomenta3D 1 z e i))
      (𝓝[<] (1 : ℝ))
      (𝓝 (-(1 / 2 : ℝ) * laplace4_3D strictWitUj (scatMomenta3D 1 z e))) := by
  set q := scatMomenta3D 1 z e
  have hqp := scatMomenta3D_props zero_lt_one hz0 hz2 he
  have hdom_int : Integrable
      (fun y : Fin 3 → Vec3 => ∏ i : Fin 3, ((1 + ‖y i‖) ^ 2 * Real.exp (-(9 * ‖y i‖))))
      volume := integrable_prod_fin3 (integrable_poly_exp_vec3 (a := 9) (by norm_num))
  have hpt : ∀ (r : ℝ) (y : Fin 3 → Vec3), 0 ≤ r → r ≤ 1 →
      ‖strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))‖ ≤
        ∏ i : Fin 3, ((1 + ‖y i‖) ^ 2 * Real.exp (-(9 * ‖y i‖))) := by
    intro r y hr0 hr1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp [strictWitUj, embed3to4]
    rw [abs_neg, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    have hsum_le : ∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i) ≤ ‖y 0‖ + ‖y 1‖ + ‖y 2‖ := by
      have hterm : ∀ i : Fin 3, inner ℝ (r • q i.castSucc) (y i) ≤ ‖y i‖ := by
        intro i
        have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm (r • q i.castSucc) (y i))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, hqp.1 i.castSucc, mul_one] at hcs
        exact le_trans hcs (mul_le_of_le_one_left (norm_nonneg _) hr1)
      rw [Fin.sum_univ_three]
      linarith [hterm 0, hterm 1, hterm 2]
    have hexp_le :
        Real.exp (-(10 * (‖y 0 - 0‖ + ‖y 1 - 0‖ + ‖y 2 - 0‖)) +
          ∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i)) ≤
        Real.exp (-(9 * ‖y 0‖)) * Real.exp (-(9 * ‖y 1‖)) * Real.exp (-(9 * ‖y 2‖)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [sub_zero]
      linarith
    have hpoly : ∀ v : Vec3, (1 : ℝ) ≤ (1 + ‖v‖) ^ 2 := fun v => by nlinarith [norm_nonneg v]
    rw [Fin.prod_univ_three]
    have h1 : Real.exp (-(9 * ‖y 0‖)) * Real.exp (-(9 * ‖y 1‖)) * Real.exp (-(9 * ‖y 2‖)) ≤
        ((1 + ‖y 0‖) ^ 2 * Real.exp (-(9 * ‖y 0‖))) *
        ((1 + ‖y 1‖) ^ 2 * Real.exp (-(9 * ‖y 1‖))) *
        ((1 + ‖y 2‖) ^ 2 * Real.exp (-(9 * ‖y 2‖))) := by
      have ha : Real.exp (-(9 * ‖y 0‖)) ≤ (1 + ‖y 0‖) ^ 2 * Real.exp (-(9 * ‖y 0‖)) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (hpoly (y 0))
      have hb : Real.exp (-(9 * ‖y 1‖)) ≤ (1 + ‖y 1‖) ^ 2 * Real.exp (-(9 * ‖y 1‖)) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (hpoly (y 1))
      have hc : Real.exp (-(9 * ‖y 2‖)) ≤ (1 + ‖y 2‖) ^ 2 * Real.exp (-(9 * ‖y 2‖)) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (hpoly (y 2))
      exact mul_le_mul (mul_le_mul ha hb (Real.exp_nonneg _) (by positivity)) hc
        (Real.exp_nonneg _) (by positivity)
    exact le_trans hexp_le h1
  have hint_r : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      Integrable (fun y : Fin 3 → Vec3 =>
        strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i)))
        volume := by
    intro r hr0 hr1
    refine hdom_int.mono' ?_ (Eventually.of_forall fun y => hpt r y hr0 hr1)
    have hc : Continuous (fun y : Fin 3 → Vec3 =>
        strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))) := by
      dsimp [strictWitUj, embed3to4]
      fun_prop
    exact hc.aestronglyMeasurable
  constructor
  · intro r hr0 hr1
    have hpos_int : 0 < ∫ y : Fin 3 → Vec3,
        -(strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))) := by
      rw [integral_pos_iff_support_of_nonneg]
      · have hsupp : Function.support (fun y : Fin 3 → Vec3 =>
            -(strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i)))) =
            Set.univ := by
          ext y
          simp only [Function.mem_support, Set.mem_univ, iff_true]
          dsimp [strictWitUj, embed3to4]
          have h1 : 0 < Real.exp (-(10 * (‖y 0 - 0‖ + ‖y 1 - 0‖ + ‖y 2 - 0‖))) *
              Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i)) := by positivity
          linarith
        rw [hsupp]
        exact pos_iff_ne_zero.mpr
          (Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure (Fin 3 → Vec3)))
            Set.univ isOpen_univ Set.univ_nonempty)
      · intro y
        dsimp [strictWitUj, embed3to4]
        have : 0 ≤ Real.exp (-(10 * (‖y 0 - 0‖ + ‖y 1 - 0‖ + ‖y 2 - 0‖))) *
            Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i)) := by positivity
        linarith
      · exact (hint_r r hr0 hr1).neg
    unfold laplace4_3D
    rw [integral_neg] at hpos_int
    linarith
  · have hlim : Tendsto
        (fun r : ℝ => laplace4_3D strictWitUj (fun i => r • q i))
        (𝓝[<] (1 : ℝ)) (𝓝 (laplace4_3D strictWitUj q)) := by
      unfold laplace4_3D
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y : Fin 3 → Vec3 => ∏ i : Fin 3, ((1 + ‖y i‖) ^ 2 * Real.exp (-(9 * ‖y i‖))))
        ?_ ?_ hdom_int ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact (hint_r r hr0.le hr1.le).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact Eventually.of_forall fun y => hpt r y hr0.le hr1.le
      · refine Eventually.of_forall fun y => ?_
        have hc : Continuous (fun r : ℝ =>
            strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))) := by
          fun_prop
        have hv : strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ ((1 : ℝ) • q i.castSucc) (y i)) =
            strictWitUj (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (q i.castSucc) (y i)) := by
          simp
        rw [← hv]
        exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    exact hlim.const_mul (-(1 / 2 : ℝ))

/-- Genuine Bochner-integral witness for `StrictSignInputs` (`m = 1, mBar = 5/2, Z = 1, c_lam = 1`). -/
noncomputable def witnessStrictSignInputs : StrictSignInputs where
  m := 1
  hm := zero_lt_one
  mBar := 5 / 2
  hmBar_lo := by norm_num
  hmBar_hi := by norm_num
  Z := 1
  hZ := zero_lt_one
  c_lam := 1
  hc_lam := zero_le_one
  U_j := strictWitUj
  hUj_meas := by
    have hc : Continuous (fun y : Fin 3 → Vec3 => strictWitUj (embed3to4 y)) := by
      dsimp [strictWitUj, embed3to4]; fun_prop
    exact hc.aestronglyMeasurable
  C_gap := 1
  hC_gap := zero_le_one
  hUj_gap := fun x u t hord => by
    dsimp [strictWitUj]
    rw [abs_neg, abs_of_pos (Real.exp_pos _), one_mul]
    have hdiam_le : diam4 x ≤ ‖x 0 - x 3‖ + ‖x 1 - x 3‖ + ‖x 2 - x 3‖ := by
      have htri : ∀ a b : Vec3, ‖a - b‖ ≤ ‖a - x 3‖ + ‖b - x 3‖ := fun a b => by
        calc
          ‖a - b‖ = ‖(a - x 3) - (b - x 3)‖ := by congr 1; abel
          _ ≤ ‖a - x 3‖ + ‖b - x 3‖ := norm_sub_le _ _
      unfold diam4
      apply max_le
      · apply max_le
        · apply max_le <;> linarith [htri (x 0) (x 1), htri (x 0) (x 2),
            norm_nonneg (x 0 - x 3), norm_nonneg (x 1 - x 3), norm_nonneg (x 2 - x 3)]
        · apply max_le <;> linarith [htri (x 1) (x 2),
            norm_nonneg (x 0 - x 3), norm_nonneg (x 1 - x 3), norm_nonneg (x 2 - x 3)]
      · apply max_le <;> linarith [norm_nonneg (x 0 - x 3), norm_nonneg (x 1 - x 3), norm_nonneg (x 2 - x 3)]
    have hspan_le : t 3 - t 0 ≤ diam4 x := by
      rcases hord.2.2.2.2 with ⟨σ, hσ⟩
      rw [hσ 3, hσ 0, ← inner_sub_right]
      have h1 := le_trans (le_abs_self _) (abs_real_inner_le_norm u (x (σ 3) - x (σ 0)))
      rw [hord.1, one_mul] at h1
      exact le_trans h1 (norm_sub_le_diam4 x (σ 3) (σ 0))
    have hg1 : 0 ≤ t 1 - t 0 := sub_nonneg.mpr hord.2.1
    have hg2 : 0 ≤ t 2 - t 1 := sub_nonneg.mpr hord.2.2.1
    have hg3 : 0 ≤ t 3 - t 2 := sub_nonneg.mpr hord.2.2.2.1
    have h1le : (1 : ℝ) ≤ (1 + diam4 x) ^ 2 := by nlinarith [diam4_nonneg x]
    have hexp_le : Real.exp (-(10 * (‖x 0 - x 3‖ + ‖x 1 - x 3‖ + ‖x 2 - x 3‖))) ≤
        Real.exp (-((5 / 2 : ℝ) * ((t 1 - t 0) + (t 3 - t 2)) + 2 * 1 * (t 2 - t 1))) := by
      apply Real.exp_le_exp.mpr
      linarith [norm_nonneg (x 0 - x 3), norm_nonneg (x 1 - x 3), norm_nonneg (x 2 - x 3)]
    exact le_trans hexp_le (le_mul_of_one_le_left (Real.exp_nonneg _) h1le)
  B := fun z e => (-(1 / 2 : ℝ) * laplace4_3D strictWitUj (scatMomenta3D 1 z e))⁻¹
  hB_pos := fun z e hz0 hz2 he =>
    inv_pos.mpr (by simpa using (strictWit_laplace_pos_and_lim hz0 hz2 he).1 1 zero_le_one le_rfl)
  LqD_reg := fun r z e =>
    (-(1 / 2 : ℝ) * laplace4_3D strictWitUj (fun i => r • scatMomenta3D 1 z e i)) / (1 - r ^ 2) ^ 4
  B_reg := fun r z e =>
    (-(1 / 2 : ℝ) * laplace4_3D strictWitUj (fun i => r • scatMomenta3D 1 z e i))⁻¹
  smearFactor := fun _ => 1
  poleFactor := fun _ => 1
  hibp := fun z e r _ _ _ hr0 hr1 => by
    have h1mr : 1 - r ^ 2 ≠ 0 := by nlinarith
    have hpos : (1 - r ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 h1mr
    field_simp [hpos, h1mr]
  hPartK_strict := fun z e r hz0 hz2 he hr0 hr1 => by
    have hI : 0 < -(1 / 2 : ℝ) * laplace4_3D strictWitUj (fun i => r • scatMomenta3D 1 z e i) :=
      (strictWit_laplace_pos_and_lim hz0 hz2 he).1 r hr0.le hr1.le
    set I := -(1 / 2 : ℝ) * laplace4_3D strictWitUj (fun i => r • scatMomenta3D 1 z e i)
    have hB : 0 < I⁻¹ + 1 := by positivity
    refine ⟨hB, ?_⟩
    have hpos : 0 < (1 - r ^ 2) ^ 4 := pow_pos (by nlinarith) 4
    have hrew : (1 : ℝ) ^ 4 / ((1 ^ 2 - r ^ 2 * 1 ^ 2) ^ 4 * (I⁻¹ + 1)) =
        (I / (1 + I)) / (1 - r ^ 2) ^ 4 := by
      have h1I : 1 + I ≠ 0 := by linarith
      field_simp [hpos.ne', hI.ne', hB.ne', h1I]
    rw [hrew]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [div_le_iff₀ (by linarith : 0 < 1 + I)]
    nlinarith
  hsmear_lim := tendsto_const_nhds
  hpole_lim := tendsto_const_nhds
  hB_lim := fun z e hz0 hz2 he => by
    have h := strictWit_laplace_pos_and_lim hz0 hz2 he
    have hpos1 : -(1 / 2 : ℝ) * laplace4_3D strictWitUj (scatMomenta3D 1 z e) ≠ 0 := by
      simpa using (h.1 1 zero_le_one le_rfl).ne'
    exact h.2.inv₀ hpos1

/-- Witness for `Scattering3DInputs ℂ` (nontrivial scattering `scatInner = 1 ≠ 0 = freeInner`). -/
noncomputable def witnessScattering3DInputs : Scattering3DInputs ℂ where
  strict := witnessStrictSignInputs
  Packet := Unit
  freeInner := fun _ _ => 0
  scatInner := fun _ _ => 1
  inRegion := fun _ _ _ _ => True
  hdisjoint_orth := fun _ _ _ _ _ _ _ _ _ => rfl
  ε₀ := 1
  hε₀ := zero_lt_one
  hGoel223_vanish := fun _ _ _ _ _ _ _ _ _ _ _ _ hall => by
    have h := hall () () trivial trivial
    norm_num at h

/-- Witness for `PairCumulantData 2`. -/
noncomputable def witnessPairCumulantData : PairCumulantData 2 where
  m := 1
  hm := zero_lt_one
  C_pair := 1
  hC_pair := zero_le_one
  U_psi := fun _ => 0
  hpair01_23 := fun _ => by simp [Real.exp_nonneg]
  hpair02_13 := fun _ => by simp [Real.exp_nonneg]
  hpair03_12 := fun _ => by simp [Real.exp_nonneg]

/-- Witness for `BackTowerData`. -/
noncomputable def witnessBackTowerData : BackTowerData where
  L_star := 1
  hL_star := le_rfl
  scales := fun k => (2 : ℝ) ^ k
  hscales_base := by simp
  hscales_grow := fun k => by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  C_err := 1
  hC_err := zero_le_one
  stepErr := fun _ => 0
  hstepErr_nonneg := fun _ => le_rfl
  hstepErr_le := fun k => by
    simp only [one_mul]
    exact Real.rpow_nonneg (pow_nonneg (by norm_num) k) _

/-- Witness for `LooseFamilyData ℂ` (exact unit vector `w = Vu = 1`, remainder `0`). -/
noncomputable def witnessLooseFamilyData (N0 : ℝ) (hN0 : 0 < N0) : LooseFamilyData ℂ where
  N0 := N0
  hN0 := hN0
  c1 := 1
  hc1 := zero_lt_one
  c2 := 1
  hc2 := zero_lt_one
  C_split := 0
  hC_split := le_rfl
  w := fun _ => 1
  Vu := fun _ _ => 1
  w_rem := fun _ _ => 0
  W1 := fun _ _ => 0
  W2 := fun _ _ => 0
  V2f := fun _ _ => 0
  hw_rem_def := fun _ _ => by simp
  hsplit_approx := fun _ _ => Eventually.of_forall fun _ => by simp
  hW1_bound := fun _ _ _ hδ => Eventually.of_forall fun _ => by simpa using hδ.le
  hW2_back := fun _ _ _ hδ => Eventually.of_forall fun _ => by simpa using hδ.le
  hV2f_perp := fun _ _ _ hδ => Eventually.of_forall fun _ => by simpa using hδ.le
  hw_rem_bdd := fun _ _ => Eventually.of_forall fun _ => by simp

/-! ### Part 2: Continuous-Spectrum Multiplication Resolvent on `L²(0, r)`

This single reusable Hilbert space `L2Ioo r = Lp ℂ 2 (volume.restrict (Ioo 0 r))` with
multiplication resolvent `(R z f)(t) = (2 + t - z)⁻¹ f(t)` supplies the exact zero-momentum
continuum fiber `H0` for BOTH `witnessTwoDimFullSystem` (`r = 1`) and `witnessHardDisk3DSystem`
(`r = 1/4`)! -/

/-- The complex Hilbert space `L²((0, r), dt)`. -/
noncomputable abbrev L2Ioo (r : ℝ) := Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) r))

/-- Clamped resolvent kernel `t ↦ (2 + max 0 t - z)⁻¹` (continuous and bounded by `(2 - z)⁻¹` on all of `ℝ`). -/
noncomputable def resKernel (z t : ℝ) : ℂ :=
  (((2 + max 0 t - z)⁻¹ : ℝ) : ℂ)

lemma resKernel_cont {z : ℝ} (hz : z < 2) : Continuous (resKernel z) := by
  unfold resKernel
  have hpos : ∀ t : ℝ, 2 + max 0 t - z ≠ 0 := fun t => by linarith [le_max_left (0 : ℝ) t]
  exact Complex.continuous_ofReal.comp
    (Continuous.inv₀ (by fun_prop) hpos)

lemma resKernel_norm_le {z : ℝ} (hz : z < 2) (t : ℝ) :
    ‖resKernel z t‖ ≤ (2 - z)⁻¹ := by
  unfold resKernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [le_max_left (0 : ℝ) t]))]
  exact inv_anti₀ (by linarith) (by linarith [le_max_left (0 : ℝ) t])

lemma memLp_resKernel_mul {r z : ℝ} (hz : z < 2) (f : L2Ioo r) :
    MemLp (fun t : ℝ => resKernel z t * f t) 2 (volume.restrict (Set.Ioo (0 : ℝ) r)) := by
  have hf := Lp.memLp f
  have hmeas : AEStronglyMeasurable (fun t : ℝ => resKernel z t * f t)
      (volume.restrict (Set.Ioo (0 : ℝ) r)) :=
    ((resKernel_cont hz).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)
  refine ((hf.norm).const_mul (2 - z)⁻¹).mono' hmeas (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (resKernel_norm_le hz t) (norm_nonneg _)

/-- The bounded multiplication resolvent `R z = (H_0 - z)⁻¹` on `L²(0, r)` for `z < 2`. -/
noncomputable def mulResolvent (r : ℝ) (z : ℝ) (hz : z < 2) : L2Ioo r →L[ℂ] L2Ioo r :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_resKernel_mul hz f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_resKernel_mul hz (f + g)).coeFn_toLp,
          (memLp_resKernel_mul hz f).coeFn_toLp,
          (memLp_resKernel_mul hz g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_resKernel_mul hz f).toLp _) ((memLp_resKernel_mul hz g).toLp _)]
          with t hfg hf hg hadd1 hadd2
        rw [hfg, hadd2, Pi.add_apply, hf, hg, hadd1, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_resKernel_mul hz (c • f)).coeFn_toLp,
          (memLp_resKernel_mul hz f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_resKernel_mul hz f).toLp _)]
          with t hcf hf hsm1 hsm2
        rw [hcf, RingHom.id_apply, hsm2, Pi.smul_apply, hf, hsm1, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul]
        ring }
    (2 - z)⁻¹
    (fun f => by
      have hC : 0 ≤ (2 - z)⁻¹ := (inv_pos.mpr (by linarith)).le
      set μ := volume.restrict (Set.Ioo (0 : ℝ) r)
      have h1 : eLpNorm (fun t : ℝ => resKernel z t * f t) 2 μ ≤
          eLpNorm (((2 - z)⁻¹ : ℝ) • (f : ℝ → ℂ)) 2 μ := by
        refine eLpNorm_mono (memLp_resKernel_mul hz f).aestronglyMeasurable fun t => ?_
        rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (resKernel_norm_le hz t) (norm_nonneg _)
      have h2 : eLpNorm (((2 - z)⁻¹ : ℝ) • (f : ℝ → ℂ)) 2 μ =
          ENNReal.ofReal (2 - z)⁻¹ * eLpNorm f 2 μ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
      have hfin : eLpNorm f 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
      have hmul_fin : ENNReal.ofReal (2 - z)⁻¹ * eLpNorm f 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      change ‖(memLp_resKernel_mul hz f).toLp _‖ ≤ (2 - z)⁻¹ * ‖f‖
      rw [Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (memLp_resKernel_mul hz f).coeFn_toLp]
      calc
        (eLpNorm (fun t => resKernel z t * f t) 2 μ).toReal
            ≤ (ENNReal.ofReal (2 - z)⁻¹ * eLpNorm f 2 μ).toReal :=
              ENNReal.toReal_mono hmul_fin (h2 ▸ h1)
        _ = (2 - z)⁻¹ * (eLpNorm f 2 μ).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

lemma mulResolvent_coeFn {r z : ℝ} (hz : z < 2) (f : L2Ioo r) :
    (mulResolvent r z hz f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) r)]
      fun t => resKernel z t * f t :=
  (memLp_resKernel_mul hz f).coeFn_toLp

/-- Unconditional resolvent family `ℝ → (L2Ioo r →L[ℂ] L2Ioo r)` equal to `mulResolvent` for `z < 2`. -/
noncomputable def mulResolventFamily (r : ℝ) (z : ℝ) : L2Ioo r →L[ℂ] L2Ioo r :=
  if hz : z < 2 then mulResolvent r z hz else 0

lemma mulResolventFamily_id {r z₁ z₂ : ℝ} (hz₁ : z₁ < 2) (hz₂ : z₂ < 2) :
    mulResolventFamily r z₁ - mulResolventFamily r z₂ =
      ((z₁ - z₂ : ℝ) : ℂ) • (mulResolventFamily r z₁).comp (mulResolventFamily r z₂) := by
  ext1 f
  simp only [mulResolventFamily, hz₁, hz₂, ↓reduceDIte]
  change mulResolvent r z₁ hz₁ f - mulResolvent r z₂ hz₂ f =
      ((z₁ - z₂ : ℝ) : ℂ) • mulResolvent r z₁ hz₁ (mulResolvent r z₂ hz₂ f)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (mulResolvent r z₁ hz₁ f) (mulResolvent r z₂ hz₂ f),
    Lp.coeFn_smul ((z₁ - z₂ : ℝ) : ℂ) (mulResolvent r z₁ hz₁ (mulResolvent r z₂ hz₂ f)),
    mulResolvent_coeFn hz₁ f, mulResolvent_coeFn hz₂ f,
    mulResolvent_coeFn hz₁ (mulResolvent r z₂ hz₂ f)] with t hsub hsm h1 h2 h12
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2, h12]
  have h12' : resKernel z₁ t * (mulResolvent r z₂ hz₂ f t) =
      resKernel z₁ t * (resKernel z₂ t * f t) := congrArg (resKernel z₁ t * ·) h2
  rw [h12']
  have hker : resKernel z₁ t - resKernel z₂ t =
      ((z₁ - z₂ : ℝ) : ℂ) * (resKernel z₁ t * resKernel z₂ t) := by
    unfold resKernel
    have hd1 : 2 + max 0 t - z₁ ≠ 0 := by linarith [le_max_left (0 : ℝ) t]
    have hd2 : 2 + max 0 t - z₂ ≠ 0 := by linarith [le_max_left (0 : ℝ) t]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp [hd1, hd2]; ring
  calc
    resKernel z₁ t * f t - resKernel z₂ t * f t = (resKernel z₁ t - resKernel z₂ t) * f t := by ring
    _ = ((z₁ - z₂ : ℝ) : ℂ) * (resKernel z₁ t * resKernel z₂ t) * f t := by rw [hker]
    _ = ((z₁ - z₂ : ℝ) : ℂ) * (resKernel z₁ t * (resKernel z₂ t * f t)) := by ring

lemma mulResolventFamily_symm {r z : ℝ} (hz : z < 2) (x y : L2Ioo r) :
    inner ℂ x (mulResolventFamily r z y) = inner ℂ (mulResolventFamily r z x) y := by
  simp only [mulResolventFamily, hz, ↓reduceDIte]
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulResolvent_coeFn hz y, mulResolvent_coeFn hz x] with t hy hx
  rw [hy, hx, RCLike.inner_apply, RCLike.inner_apply]
  have hconj : starRingEnd ℂ (resKernel z t) = resKernel z t := Complex.conj_ofReal _
  rw [map_mul, hconj]; ring

lemma mulResolventFamily_pos {r z : ℝ} (hz : z < 2) (x : L2Ioo r) :
    0 ≤ (inner ℂ x (mulResolventFamily r z x)).re := by
  simp only [mulResolventFamily, hz, ↓reduceDIte]
  rw [L2.inner_def]
  have hint : Integrable (fun t => inner ℂ (x t) (mulResolvent r z hz x t))
      (volume.restrict (Set.Ioo (0 : ℝ) r)) := L2.integrable_inner x (mulResolvent r z hz x)
  have hre : (∫ t in Set.Ioo (0 : ℝ) r, inner ℂ (x t) (mulResolvent r z hz x t)).re =
      ∫ t in Set.Ioo (0 : ℝ) r, (inner ℂ (x t) (mulResolvent r z hz x t)).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  apply integral_nonneg_of_ae
  filter_upwards [mulResolvent_coeFn hz x] with t hx
  rw [hx, RCLike.inner_apply]
  have hrew : resKernel z t * x t * (starRingEnd ℂ) (x t) =
      resKernel z t * ((‖x t‖ ^ 2 : ℝ) : ℂ) := by
    have hns : x t * (starRingEnd ℂ) (x t) = ((‖x t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc
      resKernel z t * x t * (starRingEnd ℂ) (x t) = resKernel z t * (x t * (starRingEnd ℂ) (x t)) := by ring
      _ = resKernel z t * ((‖x t‖ ^ 2 : ℝ) : ℂ) := by rw [hns]
  rw [hrew]
  unfold resKernel
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (by linarith [le_max_left (0 : ℝ) t])) (sq_nonneg _)

lemma mulResolventFamily_norm {r z : ℝ} (hz : z < 2) (x : L2Ioo r) :
    ‖mulResolventFamily r z x‖ ≤ (2 - z)⁻¹ * ‖x‖ := by
  simp only [mulResolventFamily, hz, ↓reduceDIte]
  exact le_trans ((mulResolvent r z hz).le_opNorm x)
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (by linarith)) _) (norm_nonneg x))

/-- Construct `w0 ∈ L²(0, r)` representing `t ↦ √(ρ t)` for bounded nonnegative continuous `ρ` on `(0, r)`. -/
lemma memLp_sqrt_rho {r M : ℝ} (_hr : 0 < r) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Ioo (0 : ℝ) r))
    (hρ_bdd : ∀ t ∈ Set.Ioo (0 : ℝ) r, 0 ≤ ρ t ∧ ρ t ≤ M) :
    MemLp (fun t : ℝ => ((Real.sqrt (max 0 (ρ t)) : ℝ) : ℂ)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) r)) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ((Real.sqrt (max 0 (ρ t)) : ℝ) : ℂ))
      (volume.restrict (Set.Ioo (0 : ℝ) r)) := by
    have hc : ContinuousOn (fun t : ℝ => ((Real.sqrt (max 0 (ρ t)) : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) r) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_sqrt.comp_continuousOn (ContinuousOn.sup continuousOn_const hρ_cont))
    exact hc.aestronglyMeasurable measurableSet_Ioo
  have hM : 0 ≤ Real.sqrt (max 0 M) := Real.sqrt_nonneg _
  have hconst : MemLp (fun _ : ℝ => Real.sqrt (max 0 M)) 2 (volume.restrict (Set.Ioo (0 : ℝ) r)) :=
    memLp_const _
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (max_le (le_max_left _ _) (le_trans (hρ_bdd t ht).2 (le_max_right _ _)))

noncomputable def mkL2Ioo {r M : ℝ} (hr : 0 < r) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Ioo (0 : ℝ) r))
    (hρ_bdd : ∀ t ∈ Set.Ioo (0 : ℝ) r, 0 ≤ ρ t ∧ ρ t ≤ M) : L2Ioo r :=
  (memLp_sqrt_rho hr hρ_cont hρ_bdd).toLp _

lemma inner_mulResolvent_mkL2Ioo {r M z : ℝ} (hr : 0 < r) (hz : z < 2) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Ioo (0 : ℝ) r))
    (hρ_bdd : ∀ t ∈ Set.Ioo (0 : ℝ) r, 0 ≤ ρ t ∧ ρ t ≤ M) :
    (inner ℂ (mkL2Ioo hr hρ_cont hρ_bdd)
      (mulResolventFamily r z (mkL2Ioo hr hρ_cont hρ_bdd))).re =
      ∫ t in Set.Ioo (0 : ℝ) r, ρ t / (2 + t - z) := by
  set w0 := mkL2Ioo hr hρ_cont hρ_bdd
  simp only [mulResolventFamily, hz, ↓reduceDIte]
  rw [L2.inner_def]
  have hint := L2.integrable_inner (𝕜 := ℂ) w0 (mulResolvent r z hz w0)
  have hre := (Complex.reCLM.integral_comp_comm hint).symm
  change Complex.reCLM (∫ t in Set.Ioo (0 : ℝ) r, inner ℂ (w0 t) (mulResolvent r z hz w0 t)) = _
  rw [hre]
  apply integral_congr_ae
  filter_upwards [(memLp_sqrt_rho hr hρ_cont hρ_bdd).coeFn_toLp,
    mulResolvent_coeFn hz w0, ae_restrict_mem measurableSet_Ioo] with t hw hRw ht
  have hw' : w0 t = ((Real.sqrt (max 0 (ρ t)) : ℝ) : ℂ) := hw
  change (inner ℂ (w0 t) (mulResolvent r z hz w0 t)).re = _
  rw [hRw, hw', RCLike.inner_apply, Complex.conj_ofReal]
  unfold resKernel
  rw [max_eq_right ht.1.le, max_eq_right (hρ_bdd t ht).1,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_assoc, Real.mul_self_sqrt (hρ_bdd t ht).1, inv_mul_eq_div]

lemma norm_sq_mulResolvent_mkL2Ioo {r M z : ℝ} (hr : 0 < r) (hz : z < 2) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Ioo (0 : ℝ) r))
    (hρ_bdd : ∀ t ∈ Set.Ioo (0 : ℝ) r, 0 ≤ ρ t ∧ ρ t ≤ M) :
    ‖mulResolventFamily r z (mkL2Ioo hr hρ_cont hρ_bdd)‖ ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) r, ρ t / (2 + t - z) ^ 2 := by
  set w0 := mkL2Ioo hr hρ_cont hρ_bdd
  simp only [mulResolventFamily, hz, ↓reduceDIte]
  have hsq : ‖mulResolvent r z hz w0‖ ^ 2 =
      (inner ℂ (mulResolvent r z hz w0) (mulResolvent r z hz w0)).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hsq, L2.inner_def]
  have hint := L2.integrable_inner (𝕜 := ℂ) (mulResolvent r z hz w0) (mulResolvent r z hz w0)
  have hre := (Complex.reCLM.integral_comp_comm hint).symm
  change Complex.reCLM (∫ t in Set.Ioo (0 : ℝ) r, inner ℂ (mulResolvent r z hz w0 t) (mulResolvent r z hz w0 t)) = _
  rw [hre]
  apply integral_congr_ae
  filter_upwards [(memLp_sqrt_rho hr hρ_cont hρ_bdd).coeFn_toLp,
    mulResolvent_coeFn hz w0, ae_restrict_mem measurableSet_Ioo] with t hw hRw ht
  have hw' : w0 t = ((Real.sqrt (max 0 (ρ t)) : ℝ) : ℂ) := hw
  change (inner ℂ (mulResolvent r z hz w0 t) (mulResolvent r z hz w0 t)).re = _
  rw [hRw, hw', RCLike.inner_apply, map_mul]
  unfold resKernel
  rw [Complex.conj_ofReal, Complex.conj_ofReal, max_eq_right ht.1.le, max_eq_right (hρ_bdd t ht).1]
  have hmul : (((2 + t - z)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (ρ t) : ℝ) : ℂ) *
      ((((2 + t - z)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (ρ t) : ℝ) : ℂ)) =
      (((ρ t / (2 + t - z) ^ 2 : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hsq2 : Real.sqrt (ρ t) * Real.sqrt (ρ t) = ρ t := Real.mul_self_sqrt (hρ_bdd t ht).1
    have hd : 2 + t - z ≠ 0 := by linarith [ht.1]
    field_simp [hd]; linarith
  rw [hmul, Complex.ofReal_re]

/-! ### Part 3: Full Coupled 2D Witness (`TwoDimInputs`, `SharpLimitInputs 1`, `TwoDimFullSystem`) -/

/-- Exact identity `arctan(1 / x) = π / 2 - arctan x` for `x > 0`. -/
lemma arctan_inv_eq {x : ℝ} (hx : 0 < x) :
    Real.arctan (1 / x) = Real.pi / 2 - Real.arctan x := by
  let g : ℝ → ℝ := fun t => Real.arctan t + Real.arctan t⁻¹
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have h2 : HasDerivAt (fun u : ℝ => Real.arctan u⁻¹) (1 / (1 + (t⁻¹) ^ 2) * -(t ^ 2)⁻¹) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan t⁻¹).comp t h1
    have h3 := (Real.hasDerivAt_arctan t).add h2
    have hzero : 1 / (1 + t ^ 2) + 1 / (1 + (t⁻¹) ^ 2) * -(t ^ 2)⁻¹ = 0 := by
      have hd1 : 0 < 1 + t ^ 2 := by positivity
      have hd2 : 0 < 1 + (t⁻¹) ^ 2 := by positivity
      field_simp [ht.ne', hd1.ne', hd2.ne']; ring
    rwa [hzero] at h3
  have hconst : g x = g 1 := by
    have hmono : MonotoneOn g (Set.Ioi (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ioi] at ht; rw [(hg_deriv t ht).deriv]
    have hanti : AntitoneOn g (Set.Ioi (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ioi] at ht; rw [(hg_deriv t ht).deriv]
    rcases le_total x 1 with hle | hge
    · exact le_antisymm (hmono hx zero_lt_one hle) (hanti hx zero_lt_one hle)
    · exact le_antisymm (hanti zero_lt_one hx hge) (hmono zero_lt_one hx hge)
  have hg1 : g 1 = Real.pi / 2 := by dsimp [g]; rw [inv_one, Real.arctan_one]; ring
  dsimp [g] at hconst hg1
  rw [one_div]; linarith

/-- Elementary inequality `arctan x ≤ x` for `x ≥ 0`. -/
lemma arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ => t - Real.arctan t) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact continuousOn_id.sub Real.continuous_arctan.continuousOn
    · intro t _; exact ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun u : ℝ => u - Real.arctan u) (1 - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
      rw [hd.deriv]
      have : 1 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [sq_nonneg t])
      linarith
  have h0 := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

/-- Exact integral `∫_0^1 √t / (t + τ) dt = 2 - 2 √τ arctan(1 / √τ)` for `τ > 0`. -/
lemma integral_sqrt_div_add {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, Real.sqrt t / (t + τ)) =
      2 - 2 * Real.sqrt τ * Real.arctan (1 / Real.sqrt τ) := by
  let F : ℝ → ℝ := fun t => 2 * Real.sqrt t - 2 * Real.sqrt τ * Real.arctan (Real.sqrt t / Real.sqrt τ)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Real.sqrt t / (t + τ)) t := by
    intro t ⟨ht0, _⟩
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    have hd1 : HasDerivAt (fun u : ℝ => 2 * Real.sqrt u) (2 * (1 / (2 * Real.sqrt t))) t :=
      (hasDerivAt_sqrt_of_pos ht0).const_mul 2
    have hd2a : HasDerivAt (fun u : ℝ => Real.sqrt u / Real.sqrt τ)
        ((1 / (2 * Real.sqrt t)) / Real.sqrt τ) t :=
      (hasDerivAt_sqrt_of_pos ht0).div_const (Real.sqrt τ)
    have hd2b : HasDerivAt (fun u : ℝ => Real.arctan (Real.sqrt u / Real.sqrt τ))
        (1 / (1 + (Real.sqrt t / Real.sqrt τ) ^ 2) * ((1 / (2 * Real.sqrt t)) / Real.sqrt τ)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (Real.sqrt t / Real.sqrt τ)).comp t hd2a
    have hd := hd1.sub (hd2b.const_mul (2 * Real.sqrt τ))
    have hval : 2 * (1 / (2 * Real.sqrt t)) -
        2 * Real.sqrt τ * (1 / (1 + (Real.sqrt t / Real.sqrt τ) ^ 2) * ((1 / (2 * Real.sqrt t)) / Real.sqrt τ)) =
        Real.sqrt t / (t + τ) := by
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
      have hden1 : 0 < 1 + (Real.sqrt t / Real.sqrt τ) ^ 2 := by positivity
      have hden2 : 0 < t + τ := by linarith
      rw [div_pow, hsqt, hsqτ] at hden1 ⊢
      field_simp [hst.ne', hsτ.ne', hden1.ne', hden2.ne']
      nlinarith [hsqt]
    rwa [hval] at hd
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt t / (t + τ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact Real.continuous_sqrt.continuousOn.div (by fun_prop)
      (fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  simpa [F, Real.sqrt_zero, Real.sqrt_one, zero_div, Real.arctan_zero] using hftc

/-- Exact integral `∫_0^1 √t / (t + τ)² dt = -1 / (1 + τ) + (1 / √τ) arctan(1 / √τ)` for `τ > 0`. -/
lemma integral_sqrt_div_add_sq {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, Real.sqrt t / (t + τ) ^ 2) =
      -1 / (1 + τ) + (1 / Real.sqrt τ) * Real.arctan (1 / Real.sqrt τ) := by
  let G : ℝ → ℝ := fun t =>
    -(Real.sqrt t / (t + τ)) + (1 / Real.sqrt τ) * Real.arctan (Real.sqrt t / Real.sqrt τ)
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    dsimp [G]
    refine ContinuousOn.add (ContinuousOn.neg ?_) (by fun_prop)
    exact Real.continuous_sqrt.continuousOn.div (by fun_prop) (fun t ht => ne_of_gt (by linarith [ht.1]))
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (Real.sqrt t / (t + τ) ^ 2) t := by
    intro t ⟨ht0, _⟩
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    have hd1 : HasDerivAt (fun u : ℝ => -(Real.sqrt u / (u + τ)))
        (-(((1 / (2 * Real.sqrt t)) * (t + τ) - Real.sqrt t * 1) / (t + τ) ^ 2)) t :=
      ((hasDerivAt_sqrt_of_pos ht0).div ((hasDerivAt_id' t).add_const τ) (by linarith)).neg
    have hd2a : HasDerivAt (fun u : ℝ => Real.sqrt u / Real.sqrt τ)
        ((1 / (2 * Real.sqrt t)) / Real.sqrt τ) t :=
      (hasDerivAt_sqrt_of_pos ht0).div_const (Real.sqrt τ)
    have hd2b : HasDerivAt (fun u : ℝ => Real.arctan (Real.sqrt u / Real.sqrt τ))
        (1 / (1 + (Real.sqrt t / Real.sqrt τ) ^ 2) * ((1 / (2 * Real.sqrt t)) / Real.sqrt τ)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (Real.sqrt t / Real.sqrt τ)).comp t hd2a
    have hd := hd1.add (hd2b.const_mul (1 / Real.sqrt τ))
    have hval : -(((1 / (2 * Real.sqrt t)) * (t + τ) - Real.sqrt t * 1) / (t + τ) ^ 2) +
        (1 / Real.sqrt τ) * (1 / (1 + (Real.sqrt t / Real.sqrt τ) ^ 2) *
          ((1 / (2 * Real.sqrt t)) / Real.sqrt τ)) =
        Real.sqrt t / (t + τ) ^ 2 := by
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
      have hden1 : 0 < 1 + (Real.sqrt t / Real.sqrt τ) ^ 2 := by positivity
      have hden2 : 0 < t + τ := by linarith
      rw [div_pow, hsqt, hsqτ] at hden1 ⊢
      field_simp [hst.ne', hsτ.ne', hden1.ne', hden2.ne']
      nlinarith [hsqt, hsqτ]
    rwa [hval] at hd
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt t / (t + τ) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact Real.continuous_sqrt.continuousOn.div (by fun_prop)
      (fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact (sq_pos_of_pos (by linarith [ht.1])).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hG_deriv hint
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  simpa [G, Real.sqrt_zero, Real.sqrt_one, zero_div, Real.arctan_zero, neg_div, one_div] using hftc

/-- Spectral density `ρ₁(t) = (16 / π) √t` and exact resolvent amplitude `J0_1d` for the 2D witness. -/
noncomputable def rho1d (t : ℝ) : ℝ := (16 / Real.pi) * Real.sqrt t

noncomputable def J0_1d (z : ℝ) : ℝ :=
  -(32 / Real.pi) + ∫ t in Set.Ioo (0 : ℝ) 1, rho1d t / (2 + t - z)

lemma J0_1d_eval {z : ℝ} (hz : z < 2) :
    J0_1d z = -16 * Real.sqrt (2 - z) +
      (32 / Real.pi) * Real.sqrt (2 - z) * Real.arctan (Real.sqrt (2 - z)) := by
  have hτ : 0 < 2 - z := sub_pos.mpr hz
  unfold J0_1d rho1d
  have hrew : (fun t : ℝ => (16 / Real.pi) * Real.sqrt t / (2 + t - z)) =
      fun t : ℝ => (16 / Real.pi) * (Real.sqrt t / (t + (2 - z))) := by
    ext t; ring
  rw [hrew, integral_const_mul, integral_sqrt_div_add hτ,
      arctan_inv_eq (Real.sqrt_pos.mpr hτ)]
  field_simp [Real.pi_ne_zero]; ring

set_option maxHeartbeats 600000 in
/-- Concrete witness for `TwoDimInputs` (`m = 1, Z = 1, lam = 1, δ₀ = 1/4, δ₁ = 1/4, s = -1, J0 = J0_1d`). -/
noncomputable def witnessTwoDimInputs : TwoDimInputs where
  m := 1
  hm := zero_lt_one
  Z := 1
  hZ := zero_lt_one
  lam := 1
  hlam := zero_lt_one
  s := fun _ => (-1 : ℂ)
  hs_meas := aestronglyMeasurable_const
  hs_le_one := Eventually.of_forall fun _ _ => by simp
  J0 := J0_1d
  B2D := bubble2DExact 1
  δ₀ := 1 / 4
  hδ₀ := by norm_num
  hδ₀_lt := by norm_num
  C_rest := 10
  hC_rest := by norm_num
  hB2D_nonneg := fun z hz1 hz2 => by
    have hz0 : 0 < z := by linarith
    have hz2' : z < 2 * 1 := by linarith
    rw [bubble2DExact_eq zero_lt_one hz0 hz2']
    have hκ : 0 < relKappa 1 z := Real.sqrt_pos.mpr (by nlinarith)
    exact mul_nonneg (by positivity [Real.pi_pos]) (Real.arctan_nonneg.mpr (by positivity))
  hstrict_2d := fun z hz1 hz2 => by
    have hz0 : 0 < z := by linarith
    have hz2' : z < 2 * 1 := by linarith
    rw [bubble2DExact_eq zero_lt_one hz0 hz2', J0_1d_eval (by linarith)]
    have hκ : 0 < relKappa 1 z := Real.sqrt_pos.mpr (by nlinarith)
    have hBnn : 0 ≤ (1 / (2 * Real.pi * z * relKappa 1 z)) * Real.arctan (z / (2 * relKappa 1 z)) :=
      mul_nonneg (by positivity [Real.pi_pos]) (Real.arctan_nonneg.mpr (by positivity))
    have hden : 0 < 2 * ((1 / (2 * Real.pi * z * relKappa 1 z)) * Real.arctan (z / (2 * relKappa 1 z))) +
        10 + 2 / (3 * 1) := by linarith
    refine ⟨hden, ?_⟩
    -- Show `J0_1d z ≤ -10 * √(2 - z) ≤ -10 * κ ≤ -2 / (2 B2D + 32/3)`!
    have hτ0 : 0 < 2 - z := by linarith
    have hτ4 : 2 - z < 1 / 4 := by linarith
    have hsτ_lt : Real.sqrt (2 - z) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hsτ_pos : 0 < Real.sqrt (2 - z) := Real.sqrt_pos.mpr hτ0
    have harc_le : Real.arctan (Real.sqrt (2 - z)) ≤ Real.sqrt (2 - z) := arctan_le_self hsτ_pos.le
    have h32pi : 32 / Real.pi * Real.sqrt (2 - z) ≤ 6 := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have h1 : 32 / Real.pi * Real.sqrt (2 - z) ≤ (32 / 3) * (1 / 2) := by
        apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le) hsτ_lt.le hsτ_pos.le (by norm_num)
      linarith
    have hJ_le : -16 * Real.sqrt (2 - z) +
        32 / Real.pi * Real.sqrt (2 - z) * Real.arctan (Real.sqrt (2 - z)) ≤ -10 * Real.sqrt (2 - z) := by
      have h1 : 32 / Real.pi * Real.sqrt (2 - z) * Real.arctan (Real.sqrt (2 - z)) ≤
          6 * Real.sqrt (2 - z) := by
        calc
          32 / Real.pi * Real.sqrt (2 - z) * Real.arctan (Real.sqrt (2 - z))
              ≤ (32 / Real.pi * Real.sqrt (2 - z)) * Real.sqrt (2 - z) :=
                mul_le_mul_of_nonneg_left harc_le (by positivity [Real.pi_pos])
          _ ≤ 6 * Real.sqrt (2 - z) := mul_le_mul_of_nonneg_right h32pi hsτ_pos.le
      linarith
    have hκ_le : relKappa 1 z ≤ Real.sqrt (2 - z) := by
      unfold relKappa; apply Real.sqrt_le_sqrt; nlinarith
    have h2le : 2 ≤ 10 * relKappa 1 z * (2 * ((1 / (2 * Real.pi * z * relKappa 1 z)) *
        Real.arctan (z / (2 * relKappa 1 z))) + 10 + 2 / (3 * 1)) := by
      by_cases hκlo : 1 / 50 ≤ relKappa 1 z
      · nlinarith [hBnn]
      · have hκlt : relKappa 1 z < 1 / 50 := lt_of_not_ge hκlo
        have harg_inv : 2 * relKappa 1 z / z ≤ 1 / 10 := by
          rw [div_le_iff₀ hz0]; linarith
        have harc_ge : Real.pi / 2 - 1 / 10 ≤ Real.arctan (z / (2 * relKappa 1 z)) := by
          have hinv_eq : z / (2 * relKappa 1 z) = 1 / (2 * relKappa 1 z / z) := by
            field_simp [hz0.ne', hκ.ne']
          rw [hinv_eq, arctan_inv_eq (by positivity)]
          linarith [arctan_le_self (by positivity : 0 ≤ 2 * relKappa 1 z / z)]
        have hterm : 10 * relKappa 1 z * (2 * ((1 / (2 * Real.pi * z * relKappa 1 z)) *
            Real.arctan (z / (2 * relKappa 1 z)))) ≥ 2 := by
          have h1 : 10 * relKappa 1 z * (2 * ((1 / (2 * Real.pi * z * relKappa 1 z)) *
              Real.arctan (z / (2 * relKappa 1 z)))) =
              (10 / (Real.pi * z)) * Real.arctan (z / (2 * relKappa 1 z)) := by
            field_simp [Real.pi_ne_zero, hz0.ne', hκ.ne']
          rw [h1]
          have h2 : (10 / (Real.pi * z)) * (Real.pi / 2 - 1 / 10) = 5 / z - 1 / (Real.pi * z) := by
            field_simp [Real.pi_ne_zero, hz0.ne']; ring
          have h3a : (5 : ℝ) / 2 ≤ 5 / z :=
            div_le_div_of_nonneg_left (by norm_num) hz0 (by linarith)
          have h3b : 1 / (Real.pi * z) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) (by norm_num)]
            nlinarith [Real.pi_gt_three]
          have h4 := mul_le_mul_of_nonneg_left harc_ge (by positivity [Real.pi_pos] : 0 ≤ 10 / (Real.pi * z))
          linarith
        nlinarith [hκ]
    have hdiv_le : 2 / (2 * ((1 / (2 * Real.pi * z * relKappa 1 z)) *
        Real.arctan (z / (2 * relKappa 1 z))) + 10 + 2 / (3 * 1)) ≤ 10 * relKappa 1 z :=
      (div_le_iff₀ hden).mpr (by linarith)
    simp only [one_pow, mul_one, neg_div]
    linarith
  C_B := 0
  hC_B := le_rfl
  hB2D_asymp := fun _ _ _ => by simp
  hGoel223_2d_vanish := fun ε hε hae => by
    exfalso
    have hvol : 0 < volume (Set.Ioo (0 : ℝ) ε) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hfalse : ∀ᵐ k : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) ε)), False := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with k hk hmem
      have h1 := hk hmem; norm_num at h1
    rw [ae_iff] at hfalse
    have h0 : (volume.restrict (Set.Ioo (0 : ℝ) ε)) Set.univ = 0 := by simpa using hfalse
    rw [Measure.restrict_apply_univ] at h0
    exact hvol.ne' h0
  δ₁ := 1 / 4
  hδ₁ := by norm_num
  hδ₁_lt := by norm_num
  C_P := 50
  hC_P := by norm_num
  hPoisson_halfdisk_2d := fun κ hκ0 hκ4 => by
    -- Evaluate `(κ / π) ∫_{-1/4}^{1/4} (-1) / (k² + κ²) dk = -1 + (2 / π) arctan(4 κ)`!
    have hfn : (fun k : ℝ => (if 0 < k then (-1 : ℂ) else star (-1 : ℂ)).re / (k ^ 2 + κ ^ 2)) =
        fun k : ℝ => -1 / (k ^ 2 + κ ^ 2) := by
      ext k; split_ifs <;> simp
    rw [hfn]
    have heval : (∫ k in Set.Ioo (-(1 / 4 : ℝ)) (1 / 4 : ℝ), -1 / (k ^ 2 + κ ^ 2)) =
        -(2 / κ) * Real.arctan ((1 / 4 : ℝ) / κ) := by
      have hderiv : ∀ k ∈ Set.uIcc (-(1 / 4 : ℝ)) (1 / 4 : ℝ),
          HasDerivAt (fun x : ℝ => -(1 / κ) * Real.arctan (x / κ)) (-1 / (k ^ 2 + κ ^ 2)) k := by
        intro k _
        have h1 : HasDerivAt (fun x : ℝ => x / κ) (1 / κ) k := (hasDerivAt_id k).div_const κ
        have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / κ)) (1 / (1 + (k / κ) ^ 2) * (1 / κ)) k := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (k / κ)).comp k h1
        have h3 := h2.const_mul (-(1 / κ))
        have hval : -(1 / κ) * (1 / (1 + (k / κ) ^ 2) * (1 / κ)) = -1 / (k ^ 2 + κ ^ 2) := by
          have hd1 : 0 < k ^ 2 + κ ^ 2 := by positivity
          have hd2 : 0 < 1 + (k / κ) ^ 2 := by positivity
          field_simp [hκ0.ne', hd1.ne', hd2.ne']; ring
        rwa [hval] at h3
      have hint_iv : IntervalIntegrable (fun k : ℝ => -1 / (k ^ 2 + κ ^ 2)) volume (-(1 / 4)) (1 / 4) := by
        apply ContinuousOn.intervalIntegrable
        exact continuousOn_const.div (by fun_prop) (fun k _ => by positivity)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      rw [hftc, neg_div, Real.arctan_neg]; ring
    rw [heval]
    have hpm : (κ / Real.pi) * (-(2 / κ) * Real.arctan ((1 / 4 : ℝ) / κ)) =
        -1 + (2 / Real.pi) * Real.arctan (4 * κ) := by
      have harg : (1 / 4 : ℝ) / κ = 1 / (4 * κ) := by ring
      rw [harg, arctan_inv_eq (by linarith : 0 < 4 * κ)]
      field_simp [hκ0.ne', Real.pi_ne_zero]; ring
    rw [hpm]
    -- Compare with `1 + J0_1d(2 √(1 - κ²)) / (4 κ * 2 √(1 - κ²))`:
    have hsub : 0 < 1 - κ ^ 2 := by nlinarith
    have hsq : 0 < Real.sqrt (1 - κ ^ 2) := Real.sqrt_pos.mpr hsub
    have hsq_le : Real.sqrt (1 - κ ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
    have hsq_ge : 1 / 2 ≤ Real.sqrt (1 - κ ^ 2) := by rw [Real.le_sqrt (by norm_num) hsub.le]; nlinarith
    have hz_lt2 : 2 * Real.sqrt (1 - κ ^ 2) < 2 := by
      have : Real.sqrt (1 - κ ^ 2) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; nlinarith
      linarith
    simp only [one_pow, mul_one]
    rw [J0_1d_eval hz_lt2]
    set τ := 2 - 2 * Real.sqrt (1 - κ ^ 2)
    have hτ_pos : 0 < τ := sub_pos.mpr hz_lt2
    have hτ_eq : τ = 2 * κ ^ 2 / (1 + Real.sqrt (1 - κ ^ 2)) := by
      dsimp [τ]
      have h1 : (1 - Real.sqrt (1 - κ ^ 2)) * (1 + Real.sqrt (1 - κ ^ 2)) = κ ^ 2 := by
        have := Real.sq_sqrt hsub.le; nlinarith
      rw [eq_div_iff (by linarith)]; linarith
    have hsτ_ge : κ ≤ Real.sqrt τ := by
      rw [Real.le_sqrt hκ0.le hτ_pos.le, hτ_eq, le_div_iff₀ (by linarith)]; nlinarith
    have hsτ_le : Real.sqrt τ ≤ 2 * κ := by
      rw [Real.sqrt_le_left (by linarith), hτ_eq, div_le_iff₀ (by linarith)]; nlinarith
    have hdiff_sτ : Real.sqrt τ - κ ≤ 2 * κ ^ 2 := by
      have h1 : (Real.sqrt τ - κ) * (Real.sqrt τ + κ) = τ - κ ^ 2 := by
        rw [show (Real.sqrt τ - κ) * (Real.sqrt τ + κ) = Real.sqrt τ ^ 2 - κ ^ 2 by ring,
            Real.sq_sqrt hτ_pos.le]
      have h2 : τ - κ ^ 2 = κ ^ 2 * (1 - Real.sqrt (1 - κ ^ 2)) / (1 + Real.sqrt (1 - κ ^ 2)) := by
        rw [hτ_eq]; field_simp [(by linarith : 1 + Real.sqrt (1 - κ ^ 2) ≠ 0)]; ring
      have h3 : 1 - Real.sqrt (1 - κ ^ 2) ≤ κ ^ 2 := by
        have : (1 - Real.sqrt (1 - κ ^ 2)) * (1 + Real.sqrt (1 - κ ^ 2)) = κ ^ 2 := by
          have := Real.sq_sqrt hsub.le; nlinarith
        nlinarith
      have h4 : τ - κ ^ 2 ≤ κ ^ 3 := by
        rw [h2, div_le_iff₀ (by linarith)]
        have h4a : κ ^ 2 * (1 - Real.sqrt (1 - κ ^ 2)) ≤ κ ^ 2 * κ ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg κ)
        have h4b : κ ^ 2 * κ ^ 2 ≤ κ ^ 3 := by nlinarith [sq_nonneg κ, hκ0, hκ4]
        nlinarith [sq_nonneg κ, hκ0, hsq]
      nlinarith [hsτ_ge, hκ0]
    -- Now bound `|(-1 + (2/π) arctan(4κ)) - (1 + (-16 √τ + (32/π) √τ arctan(√τ)) / (8 κ √(1-κ²)))|`:
    have hS_rew : 1 + (-16 * Real.sqrt τ + 32 / Real.pi * Real.sqrt τ * Real.arctan (Real.sqrt τ)) /
        (4 * κ * (2 * Real.sqrt (1 - κ ^ 2))) =
        -1 - 2 * ((Real.sqrt τ - κ) / (κ * Real.sqrt (1 - κ ^ 2))) -
          2 * ((1 - Real.sqrt (1 - κ ^ 2)) / Real.sqrt (1 - κ ^ 2)) +
          (4 / Real.pi) * (Real.sqrt τ / κ) * (Real.arctan (Real.sqrt τ) / Real.sqrt (1 - κ ^ 2)) := by
      field_simp [hκ0.ne', hsq.ne', Real.pi_ne_zero]; ring
    rw [hS_rew]
    have hterm1 : |(2 / Real.pi) * Real.arctan (4 * κ)| ≤ 8 * κ := by
      rw [abs_of_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (Real.arctan_nonneg.mpr (by linarith)))]
      have h1 : Real.arctan (4 * κ) ≤ 4 * κ := arctan_le_self (by linarith)
      have h2 : 2 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]
      nlinarith [Real.arctan_nonneg.mpr (by linarith : (0 : ℝ) ≤ 4 * κ)]
    have hterm2 : 0 ≤ 2 * ((Real.sqrt τ - κ) / (κ * Real.sqrt (1 - κ ^ 2))) ∧
        2 * ((Real.sqrt τ - κ) / (κ * Real.sqrt (1 - κ ^ 2))) ≤ 8 * κ := by
      constructor
      · exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
      · rw [mul_div_assoc', div_le_iff₀ (mul_pos hκ0 hsq)]
        nlinarith [hdiff_sτ, hsq_ge, hκ0]
    have hterm3 : 0 ≤ 2 * ((1 - Real.sqrt (1 - κ ^ 2)) / Real.sqrt (1 - κ ^ 2)) ∧
        2 * ((1 - Real.sqrt (1 - κ ^ 2)) / Real.sqrt (1 - κ ^ 2)) ≤ 4 * κ := by
      have h1 : 1 - Real.sqrt (1 - κ ^ 2) ≤ κ ^ 2 := by
        have : (1 - Real.sqrt (1 - κ ^ 2)) * (1 + Real.sqrt (1 - κ ^ 2)) = κ ^ 2 := by
          have := Real.sq_sqrt hsub.le; nlinarith
        nlinarith
      constructor
      · exact mul_nonneg (by norm_num) (div_nonneg (by linarith) hsq.le)
      · rw [mul_div_assoc', div_le_iff₀ hsq]; nlinarith [hκ0, hκ4, hsq_ge]
    have hterm4 : 0 ≤ (4 / Real.pi) * (Real.sqrt τ / κ) * (Real.arctan (Real.sqrt τ) / Real.sqrt (1 - κ ^ 2)) ∧
        (4 / Real.pi) * (Real.sqrt τ / κ) * (Real.arctan (Real.sqrt τ) / Real.sqrt (1 - κ ^ 2)) ≤ 16 * κ := by
      have harc : Real.arctan (Real.sqrt τ) ≤ Real.sqrt τ := arctan_le_self (Real.sqrt_nonneg _)
      have h4pi : 4 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]
      have hsτκ : Real.sqrt τ / κ ≤ 2 := (div_le_iff₀ hκ0).mpr (by linarith)
      have ha_div : Real.arctan (Real.sqrt τ) / Real.sqrt (1 - κ ^ 2) ≤ 4 * κ := by
        rw [div_le_iff₀ hsq]
        have h1 : Real.arctan (Real.sqrt τ) ≤ 2 * κ := le_trans harc hsτ_le
        have h2 : 2 * κ ≤ 4 * κ * Real.sqrt (1 - κ ^ 2) := by nlinarith [hsq_ge, hκ0]
        linarith
      constructor
      · exact mul_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (div_nonneg (Real.sqrt_nonneg _) hκ0.le))
          (div_nonneg (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)) hsq.le)
      · calc
          (4 / Real.pi) * (Real.sqrt τ / κ) * (Real.arctan (Real.sqrt τ) / Real.sqrt (1 - κ ^ 2))
              ≤ (2 * 2) * (4 * κ) := by
                apply mul_le_mul (mul_le_mul h4pi hsτκ (div_nonneg (Real.sqrt_nonneg _) hκ0.le) (by norm_num))
                  ha_div (div_nonneg (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)) hsq.le) (by norm_num)
          _ = 16 * κ := by ring
    have hbig : -1 + 2 / Real.pi * Real.arctan (4 * κ) -
        (-1 - 2 * ((Real.sqrt τ - κ) / (κ * Real.sqrt (1 - κ ^ 2))) -
          2 * ((1 - Real.sqrt (1 - κ ^ 2)) / Real.sqrt (1 - κ ^ 2)) +
          4 / Real.pi * (Real.sqrt τ / κ) * (Real.arctan (Real.sqrt τ) / Real.sqrt (1 - κ ^ 2))) =
        2 / Real.pi * Real.arctan (4 * κ) +
          2 * ((Real.sqrt τ - κ) / (κ * Real.sqrt (1 - κ ^ 2))) +
          2 * ((1 - Real.sqrt (1 - κ ^ 2)) / Real.sqrt (1 - κ ^ 2)) -
          4 / Real.pi * (Real.sqrt τ / κ) * (Real.arctan (Real.sqrt τ) / Real.sqrt (1 - κ ^ 2)) := by ring
    rw [hbig, abs_le]
    have h1 := abs_le.mp hterm1
    constructor <;> linarith

/-- Constant source vector `w0_1d ∈ L²(0, 1)` for `witnessSharpLimitInputs1`. -/
noncomputable def w0_1d : L2Ioo 1 :=
  mkL2Ioo (M := 16 / Real.pi) zero_lt_one
    (ρ := rho1d)
    (by unfold rho1d; fun_prop)
    (fun t ⟨ht0, ht1⟩ => by
      unfold rho1d
      refine ⟨by positivity [Real.pi_pos], ?_⟩
      have : Real.sqrt t ≤ 1 := by rw [Real.sqrt_le_one]; exact ht1.le
      nlinarith [show 0 ≤ 16 / Real.pi by positivity [Real.pi_pos]])

/-- Witness for `SharpLimitInputs 1 ℂ (L2Ioo 1)` matching `witnessTwoDimInputs` (`J0 = J0_1d`). -/
noncomputable def witnessSharpLimitInputs1 : SharpLimitInputs 1 ℂ (L2Ioo 1) where
  hd_sp := Or.inl rfl
  m := 1
  hm := zero_lt_one
  Z := 1
  hZ := zero_lt_one
  t0 := 2
  ht0 := by norm_num
  r_s := 1 / 2
  hr_s := by norm_num
  hr_s_lt := by norm_num
  R := mulResolventFamily 1
  hR_id := fun _ _ _ hz1 _ hz2 => mulResolventFamily_id (by linarith) (by linarith)
  hR_symm := fun _ _ hz x y => mulResolventFamily_symm (by linarith) x y
  hR_pos := fun _ _ hz x => mulResolventFamily_pos (by linarith) x
  hR_norm := fun _ _ hz x => by simpa using mulResolventFamily_norm (by linarith) x
  wBar := fun _ => w0_1d
  wBar' := fun _ => 0
  h_an := fun _ => -(32 / Real.pi)
  h_an' := fun _ => 0
  C_w := 0
  hC_w := le_rfl
  hwBar_deriv := fun ζ _ _ => ⟨hasDerivAt_const ζ w0_1d, by simp⟩
  hh_an_deriv := fun z _ _ => ⟨hasDerivAt_const z (-(32 / Real.pi)), by simp⟩
  J0 := J0_1d
  hJ0_eq_res := fun z _ hz2 => by
    unfold J0_1d w0_1d
    rw [inner_mulResolvent_mkL2Ioo zero_lt_one (by linarith)]
  vFar := fun z _ => (Real.exp (-4) / 4) * |J0_1d z| * Real.sqrt (greenNormSq 1 (relKappa 1 z))
  gFar := fun z _ => Real.sqrt (greenNormSq 1 (relKappa 1 z))
  gNear := fun _ _ => 0
  hvFar_nonneg := fun _ _ => by positivity
  hgFar_nonneg := fun _ _ => Real.sqrt_nonneg _
  hgNear_nonneg := fun _ _ => le_rfl
  hg_pythag := fun z _ hz1 hz2 _ => by
    have hκ : 0 < relKappa 1 z := Real.sqrt_pos.mpr (by nlinarith)
    have hgn : 0 ≤ greenNormSq 1 (relKappa 1 z) := by unfold greenNormSq; simp; positivity
    simp [Real.sq_sqrt hgn]
  C_gNear := 0
  hC_gNear := le_rfl
  hgNear_bound := fun _ _ _ _ _ => by simp
  C_far := 0
  hC_far := le_rfl
  C_far1 := 0
  hC_far1 := le_rfl
  hfar_est := fun z _ _ _ _ => by
    have hval : Real.exp (-2 * 2 * 1) / (4 * 1) = Real.exp (-4) / 4 := by norm_num
    rw [hval, sub_self, abs_zero]; simp
  looseOfBlowup := fun _ =>
    witnessLooseFamilyData ((1 ^ 2 / (4 * (1 : ℝ) ^ 2)) * Real.exp (-4 * 2 * 1)) (by positivity)
  hloose_N0 := fun _ => rfl
  hloose_norm := fun _ => by simp [witnessLooseFamilyData]
  hloose_fiber := fun _ _ _ => by
    -- Show `1 - (J0_1d z)² / (32 κ³ ‖R z w0_1d‖²) → 0` as `z ↑ 2`!
    have hτ0 : Tendsto (fun z : ℝ => 2 - z) (𝓝[<] (2 * (1 : ℝ))) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun z : ℝ => 2 - z) (𝓝[<] (2 * (1 : ℝ))) (𝓝 (2 - 2)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left (by simpa using nhdsWithin_le_nhds (s := Set.Iio (2 * (1 : ℝ)))))
        simpa using h1
      · filter_upwards [self_mem_nhdsWithin] with z hz
        show 0 < 2 - z; linarith [show z < 2 * 1 from hz]
    have hsτ0 : Tendsto (fun z : ℝ => Real.sqrt (2 - z)) (𝓝[<] (2 * (1 : ℝ))) (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp (hτ0.mono_right nhdsWithin_le_nhds)
    have hJ_rat : Tendsto (fun z : ℝ => J0_1d z / Real.sqrt (2 - z)) (𝓝[<] (2 * (1 : ℝ))) (𝓝 (-16)) := by
      have hlim : Tendsto (fun z : ℝ => -16 + (32 / Real.pi) * Real.arctan (Real.sqrt (2 - z)))
          (𝓝[<] (2 * (1 : ℝ))) (𝓝 (-16)) := by
        have h1 : Tendsto (fun z : ℝ => Real.arctan (Real.sqrt (2 - z))) (𝓝[<] (2 * (1 : ℝ))) (𝓝 0) := by
          simpa [Function.comp_def, Real.arctan_zero] using (Real.continuous_arctan.tendsto 0).comp hsτ0
        simpa using tendsto_const_nhds.add (h1.const_mul (32 / Real.pi))
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz2 : z < 2 := by linarith [show z < 2 * 1 from hz]
      have hsτp : 0 < Real.sqrt (2 - z) := Real.sqrt_pos.mpr (by linarith)
      rw [J0_1d_eval hz2]
      field_simp [hsτp.ne']
    have hκ_rat : Tendsto (fun z : ℝ => relKappa 1 z / Real.sqrt (2 - z)) (𝓝[<] (2 * (1 : ℝ))) (𝓝 1) := by
      have hlim : Tendsto (fun z : ℝ => Real.sqrt ((2 + z) / 4)) (𝓝[<] (2 * (1 : ℝ))) (𝓝 1) := by
        have hc : Continuous (fun z : ℝ => Real.sqrt ((2 + z) / 4)) := by fun_prop
        have hv : Real.sqrt ((2 + (2 : ℝ)) / 4) = 1 := by norm_num
        have h0 := (hc.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Iio (2 * (1 : ℝ))))
        simpa [hv] using h0
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 * 1 by norm_num)] with z ⟨hz1, hz2⟩
      unfold relKappa
      rw [← Real.sqrt_div (by nlinarith)]
      congr 1; field_simp [(by linarith : 2 - z ≠ 0)]; ring
    have hu_rat : Tendsto (fun z : ℝ => Real.sqrt (2 - z) * ‖mulResolventFamily 1 z w0_1d‖ ^ 2)
        (𝓝[<] (2 * (1 : ℝ))) (𝓝 8) := by
      have hlim : Tendsto
          (fun z : ℝ => (16 / Real.pi) *
            (-(Real.sqrt (2 - z) / (1 + (2 - z))) + (Real.pi / 2 - Real.arctan (Real.sqrt (2 - z)))))
          (𝓝[<] (2 * (1 : ℝ))) (𝓝 8) := by
        have h1 : Tendsto (fun z : ℝ => -(Real.sqrt (2 - z) / (1 + (2 - z))))
            (𝓝[<] (2 * (1 : ℝ))) (𝓝 0) := by
          have hd : Tendsto (fun z : ℝ => 1 + (2 - z)) (𝓝[<] (2 * (1 : ℝ))) (𝓝 1) := by
            simpa using tendsto_const_nhds.add (hτ0.mono_right nhdsWithin_le_nhds)
          simpa using (hsτ0.div hd one_ne_zero).neg
        have h2 : Tendsto (fun z : ℝ => Real.pi / 2 - Real.arctan (Real.sqrt (2 - z)))
            (𝓝[<] (2 * (1 : ℝ))) (𝓝 (Real.pi / 2)) := by
          have ha : Tendsto (fun z : ℝ => Real.arctan (Real.sqrt (2 - z))) (𝓝[<] (2 * (1 : ℝ))) (𝓝 0) := by
            simpa [Function.comp_def, Real.arctan_zero] using (Real.continuous_arctan.tendsto 0).comp hsτ0
          simpa using tendsto_const_nhds.sub ha
        have h3 := (h1.add h2).const_mul (16 / Real.pi)
        have hv : (16 / Real.pi) * (0 + Real.pi / 2) = 8 := by field_simp [Real.pi_ne_zero]; ring
        rwa [hv] at h3
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz2 : z < 2 := by linarith [show z < 2 * 1 from hz]
      have hτp : 0 < 2 - z := sub_pos.mpr hz2
      have hsτp : 0 < Real.sqrt (2 - z) := Real.sqrt_pos.mpr hτp
      unfold w0_1d
      rw [norm_sq_mulResolvent_mkL2Ioo zero_lt_one hz2]
      have hrew : (fun t : ℝ => rho1d t / (2 + t - z) ^ 2) =
          fun t : ℝ => (16 / Real.pi) * (Real.sqrt t / (t + (2 - z)) ^ 2) := by
        ext t; unfold rho1d; ring
      rw [hrew, integral_const_mul, integral_sqrt_div_add_sq hτp, arctan_inv_eq hsτp]
      field_simp [hsτp.ne', Real.pi_ne_zero, (by linarith : 1 + (2 - z) ≠ 0)]
    have hprod : Tendsto
        (fun z : ℝ => (1 : ℝ) -
          (J0_1d z / Real.sqrt (2 - z)) ^ 2 /
            (32 * (relKappa 1 z / Real.sqrt (2 - z)) ^ 3 *
              (Real.sqrt (2 - z) * ‖mulResolventFamily 1 z w0_1d‖ ^ 2)))
        (𝓝[<] (2 * (1 : ℝ))) (𝓝 0) := by
      have hnum := hJ_rat.pow 2
      have hden := ((hκ_rat.pow 3).const_mul 32).mul hu_rat
      have hdiv := hnum.div hden (by norm_num)
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have hv : (1 : ℝ) - (-16 : ℝ) ^ 2 / (32 * (1 : ℝ) ^ 3 * 8) = 0 := by norm_num
      rwa [hv] at h1
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 * 1 by norm_num)] with z ⟨hz1, hz2⟩
    have hτp : 0 < 2 - z := by linarith
    have hsτp : 0 < Real.sqrt (2 - z) := Real.sqrt_pos.mpr hτp
    have hκp : 0 < relKappa 1 z := Real.sqrt_pos.mpr (by nlinarith)
    have hgn : greenNormSq 1 (relKappa 1 z) = 1 / (4 * (relKappa 1 z) ^ 3) := by
      unfold greenNormSq; simp
    have hgn_nn : 0 ≤ 1 / (4 * (relKappa 1 z) ^ 3) := by positivity
    have hexp : Real.exp (-4 * 2 * 1) = (Real.exp (-4)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos _
    dsimp [witnessLooseFamilyData]
    have hinner : ((1 : ℂ) * (starRingEnd ℂ) 1).re = 1 := by simp
    simp only [hinner, hgn, one_pow, div_pow, mul_pow, Real.sq_sqrt hgn_nn, sq_abs, hexp]
    field_simp [hκp.ne', hsτp.ne', hexp_pos.ne']
    ring

/-- Concrete witness for the full coupled 2D system `TwoDimFullSystem ℂ (L2Ioo 1)` of Theorem 1.3. -/
noncomputable def witnessTwoDimFullSystem : TwoDimFullSystem ℂ (L2Ioo 1) where
  twod := witnessTwoDimInputs
  sharp := witnessSharpLimitInputs1
  hm_eq := rfl
  hZ_eq := rfl
  hJ0_eq := rfl

/-! ### Part 4: Full Coupled 3D Hard-Disk Witness (`Slow3DInputs`, `SharpLimitInputs 2`, `HardDisk3DSystem`) -/

/-- Exact 3D hard-disk logarithmic spectral density `ρ₂(ε) = 32 π / ((log(1/ε) + 10)² + π²)` on `(0, 1/4)`. -/
noncomputable def rho3d (ε : ℝ) : ℝ :=
  32 * Real.pi / ((Real.log (1 / ε) + 10) ^ 2 + Real.pi ^ 2)

/-- Exact unitary upper-axis boundary amplitude `J0_bv_3d(M)` for `M > 2`. -/
noncomputable def J0_bv_3d (M : ℝ) : ℂ :=
  if 2 < M then
    ((32 * Real.pi : ℝ) : ℂ) *
      ((-(Real.log (1 / (M - 2)) + 10 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ)) /
      ((((Real.log (1 / (M - 2)) + 10) ^ 2 + Real.pi ^ 2 : ℝ) : ℂ))
  else 0

/-- Exact 3D s-wave phase `s0_3d(k)` matching `J0_bv_3d` on `massFromK 1 k < 2 + 1/4`. -/
noncomputable def s0_3d (k : ℝ) : ℂ :=
  if 0 < k ∧ massFromK 1 k < 2 + 1 / 4 then
    1 + Complex.I * J0_bv_3d (massFromK 1 k) / ((8 * (1 : ℝ) ^ 2 * massFromK 1 k : ℝ) : ℂ)
  else 1

/-- Finite threshold constant `c0_3d = ∫_0^{1/4} ρ₂(ε) / ε dε`. -/
noncomputable def c0_3d : ℝ :=
  ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / ε

/-- Exact Stieltjes analytic amplitude `J0_holo_3d(z) = -c0_3d + ∫_0^{1/4} ρ₂(ε) / (2 + ε - z) dε`. -/
noncomputable def J0_holo_3d (z : ℂ) : ℂ :=
  ((-c0_3d : ℝ) : ℂ) +
    ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), ((rho3d ε : ℝ) : ℂ) / ((((2 + ε : ℝ) : ℂ)) - z)

/-- Real below-threshold amplitude `J0_3d(z) = (J0_holo_3d z).re`. -/
noncomputable def J0_3d (z : ℝ) : ℝ := (J0_holo_3d (z : ℂ)).re

lemma J0_bv_3d_props {ε : ℝ} (hε : 0 < ε) :
    (J0_bv_3d (2 + ε)).im / Real.pi = rho3d ε ∧
    (J0_bv_3d (2 + ε)).re =
      -(32 * Real.pi) * (Real.log (1 / ε) + 10) / ((Real.log (1 / ε) + 10) ^ 2 + Real.pi ^ 2) ∧
    ‖J0_bv_3d (2 + ε)‖ ^ 2 = 32 * (J0_bv_3d (2 + ε)).im ∧
    J0_bv_3d (2 + ε) ≠ 0 ∧
    ‖(1 : ℂ) + Complex.I * J0_bv_3d (2 + ε) / ((8 * (1 : ℝ) ^ 2 * (2 + ε) : ℝ) : ℂ)‖ ≤ 1 := by
  have h2 : 2 < 2 + ε := by linarith
  have hsub : 2 + ε - 2 = ε := by ring
  set L : ℝ := Real.log (1 / ε) + 10
  set D : ℝ := L ^ 2 + Real.pi ^ 2
  have hD : 0 < D := by dsimp [D]; positivity [Real.pi_pos]
  have hdef : J0_bv_3d (2 + ε) =
      ((32 * Real.pi : ℝ) : ℂ) * (((-L : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ)) / (D : ℂ) := by
    unfold J0_bv_3d; simp only [h2, ↓reduceIte, hsub, Complex.ofReal_neg]; rfl
  have hre : (J0_bv_3d (2 + ε)).re = -(32 * Real.pi) * L / D := by
    rw [hdef, Complex.div_ofReal_re]
    simp [Complex.mul_re]
  have him : (J0_bv_3d (2 + ε)).im = 32 * Real.pi ^ 2 / D := by
    rw [hdef, Complex.div_ofReal_im]
    simp [Complex.mul_im]; ring
  have hnorm2 : ‖J0_bv_3d (2 + ε)‖ ^ 2 = 32 * (J0_bv_3d (2 + ε)).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hD_eq : L ^ 2 + Real.pi ^ 2 = D := rfl
    field_simp [hD.ne']
    nlinarith [hD_eq]
  have hne : J0_bv_3d (2 + ε) ≠ 0 := by
    intro h0
    have him0 : (J0_bv_3d (2 + ε)).im = 0 := by rw [h0]; simp
    rw [him] at him0
    have : 0 < 32 * Real.pi ^ 2 / D := by positivity [Real.pi_pos]
    linarith
  have hunit : ‖(1 : ℂ) + Complex.I * J0_bv_3d (2 + ε) / ((8 * (1 : ℝ) ^ 2 * (2 + ε) : ℝ) : ℂ)‖ ≤ 1 := by
    set α : ℝ := 8 * (1 : ℝ) ^ 2 * (2 + ε)
    have hα : 0 < α := by dsimp [α]; positivity
    have hsq : ‖(1 : ℂ) + Complex.I * J0_bv_3d (2 + ε) / (α : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre1 : ((1 : ℂ) + Complex.I * J0_bv_3d (2 + ε) / (α : ℂ)).re = 1 - (J0_bv_3d (2 + ε)).im / α := by
        simp [Complex.div_ofReal_re, Complex.mul_re]; ring
      have him1 : ((1 : ℂ) + Complex.I * J0_bv_3d (2 + ε) / (α : ℂ)).im = (J0_bv_3d (2 + ε)).re / α := by
        simp [Complex.div_ofReal_im, Complex.mul_im]
      rw [hre1, him1]
      have hJsq : (J0_bv_3d (2 + ε)).re ^ 2 + (J0_bv_3d (2 + ε)).im ^ 2 = 32 * (J0_bv_3d (2 + ε)).im := by
        rw [← hnorm2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hexp : (1 - (J0_bv_3d (2 + ε)).im / α) * (1 - (J0_bv_3d (2 + ε)).im / α) +
          (J0_bv_3d (2 + ε)).re / α * ((J0_bv_3d (2 + ε)).re / α) =
          1 + ((J0_bv_3d (2 + ε)).re ^ 2 + (J0_bv_3d (2 + ε)).im ^ 2 - 2 * α * (J0_bv_3d (2 + ε)).im) / α ^ 2 := by
        field_simp [hα.ne']; ring
      rw [hexp, hJsq]
      have him_pos : 0 < (J0_bv_3d (2 + ε)).im := by rw [him]; positivity [Real.pi_pos]
      have hnum : 32 * (J0_bv_3d (2 + ε)).im - 2 * α * (J0_bv_3d (2 + ε)).im ≤ 0 := by
        dsimp [α]; nlinarith
      have hdiv : (32 * (J0_bv_3d (2 + ε)).im - 2 * α * (J0_bv_3d (2 + ε)).im) / α ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg α)
      linarith
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * J0_bv_3d (2 + ε) / (α : ℂ))]
  refine ⟨?_, hre, hnorm2, hne, hunit⟩
  rw [him]; unfold rho3d; dsimp [D, L]; field_simp [Real.pi_ne_zero]

lemma rho3d_bounds {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    0 ≤ rho3d ε ∧
    rho3d ε ≤ 32 * Real.pi ∧
    (32 * Real.pi / (11 / 10 : ℝ)) / (Real.log (1 / ε) + 10) ^ 2 ≤ rho3d ε ∧
    rho3d ε ≤ 32 * Real.pi / (Real.log (1 / ε) + 10) ^ 2 := by
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
  have hL : 10 ≤ Real.log (1 / ε) + 10 := by linarith
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have h1 : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  unfold rho3d
  refine ⟨by positivity [Real.pi_pos], ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity [Real.pi_pos])]
    have hge1 : 1 ≤ (Real.log (1 / ε) + 10) ^ 2 + Real.pi ^ 2 := by nlinarith [hL, sq_nonneg Real.pi]
    nlinarith [Real.pi_pos, hge1]
  · rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])
    nlinarith [hL, hpi2]
  · apply div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by positivity)
    linarith [sq_nonneg Real.pi]

lemma continuousOn_log_inv_add10 (s : Set ℝ) (hs : ∀ ε ∈ s, 0 < ε) :
    ContinuousOn (fun ε : ℝ => Real.log (1 / ε) + 10) s :=
  ContinuousOn.add
    (ContinuousOn.log (continuousOn_const.div continuousOn_id (fun ε hε => (hs ε hε).ne'))
      (fun ε hε => (div_pos zero_lt_one (hs ε hε)).ne'))
    continuousOn_const

lemma continuousOn_rho3d (s : Set ℝ) (hs : ∀ ε ∈ s, 0 < ε) :
    ContinuousOn rho3d s := by
  unfold rho3d
  exact continuousOn_const.div
    (ContinuousOn.add ((continuousOn_log_inv_add10 s hs).pow 2) continuousOn_const)
    (fun _ _ => by positivity [Real.pi_pos])

/-- Exact integral `∫_a^b 1 / (ε * (log(1/ε) + 10)²) dε = 1 / (log(1/b) + 10) - 1 / (log(1/a) + 10)` for `0 < a ≤ b ≤ 1/4`. -/
lemma integral_inv_mul_log_sq_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 4) :
    (∫ ε in Set.Ioo a b, 1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) =
      1 / (Real.log (1 / b) + 10) - 1 / (Real.log (1 / a) + 10) := by
  let F : ℝ → ℝ := fun ε => 1 / (Real.log (1 / ε) + 10)
  have hderiv : ∀ ε ∈ Set.uIcc a b, HasDerivAt F (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) ε := by
    intro ε hε
    rw [Set.uIcc_of_le hab] at hε
    have hε0 : 0 < ε := lt_of_lt_of_le ha hε.1
    have hε4 : ε ≤ 1 / 4 := le_trans hε.2 hb
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
    have hL : 0 < Real.log (1 / ε) + 10 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / ε ^ 2)) ε := by
      have hd := hasDerivAt_inv hε0.ne'
      convert hd using 1
      · ext x; exact one_div x
      · ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 / x) + 10) (-(1 / ε)) ε := by
      convert (h1.log (div_pos zero_lt_one hε0).ne').add (hasDerivAt_const ε (10 : ℝ)) using 1
      field_simp [hε0.ne']; ring
    have h3 := (hasDerivAt_const ε (1 : ℝ)).div h2 hL.ne'
    convert h3 using 1
    field_simp [hε0.ne', hL.ne']; ring
  have hint : IntervalIntegrable (fun ε : ℝ => 1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_id.mul ((continuousOn_log_inv_add10 (Set.Icc a b)
      (fun ε hε => lt_of_lt_of_le ha hε.1)).pow 2)) ?_
    intro ε hε
    have hε0 : 0 < ε := lt_of_lt_of_le ha hε.1
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith [hε.2]))
    have hL : 0 < Real.log (1 / ε) + 10 := by linarith
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  exact hftc

/-- Exact improper integral on `(0, b]` (`0 < b ≤ 1/4`): `∫_0^b 1 / (ε (log(1/ε) + 10)²) = 1 / (log(1/b) + 10)`. -/
lemma integral_inv_mul_log_sq_zero {b : ℝ} (hb0 : 0 < b) (hb4 : b ≤ 1 / 4) :
    IntegrableOn (fun ε : ℝ => 1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) (Set.Ioo (0 : ℝ) b) volume ∧
    (∫ ε in Set.Ioo (0 : ℝ) b, 1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) = 1 / (Real.log (1 / b) + 10) := by
  set f : ℝ → ℝ := fun ε => 1 / (ε * (Real.log (1 / ε) + 10) ^ 2)
  set μ := volume.restrict (Set.Ioo (0 : ℝ) b)
  have hf_cont : ContinuousOn f (Set.Ioo (0 : ℝ) b) := by
    dsimp [f]
    refine continuousOn_const.div (continuousOn_id.mul ((continuousOn_log_inv_add10 (Set.Ioo (0 : ℝ) b)
      (fun ε hε => hε.1)).pow 2)) ?_
    intro ε hε
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε.1).mpr (by linarith [hε.2]))
    have hL : 0 < Real.log (1 / ε) + 10 := by linarith
    exact mul_ne_zero hε.1.ne' (sq_pos_of_pos hL).ne'
  have hf_meas : AEStronglyMeasurable f μ := hf_cont.aestronglyMeasurable measurableSet_Ioo
  let a_seq : ℕ → ℝ := fun n => b / (n + 2 : ℝ)
  have ha_pos : ∀ n : ℕ, 0 < a_seq n := fun n => by dsimp [a_seq]; positivity
  have ha_lt : ∀ n : ℕ, a_seq n < b := fun n => by
    dsimp [a_seq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 2 : ℝ))]
    have : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    nlinarith
  have ha_anti : Antitone a_seq := by
    intro m n hmn; dsimp [a_seq]
    apply div_le_div_of_nonneg_left hb0.le (by positivity)
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have ha_lim : Tendsto a_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  let g_seq : ℕ → ℝ → ENNReal := fun n => Set.indicator (Set.Ioo (a_seq n) b) (fun ε => ENNReal.ofReal (f ε))
  have hg_meas : ∀ n : ℕ, AEMeasurable (g_seq n) μ := fun n =>
    (hf_meas.aemeasurable.ennreal_ofReal).indicator measurableSet_Ioo
  have hg_mono : ∀ᵐ ε : ℝ ∂μ, Monotone (fun n => g_seq n ε) := by
    refine Eventually.of_forall fun ε m n hmn => ?_
    dsimp [g_seq]
    by_cases hmem : ε ∈ Set.Ioo (a_seq m) b
    · have hmem' : ε ∈ Set.Ioo (a_seq n) b := ⟨lt_of_le_of_lt (ha_anti hmn) hmem.1, hmem.2⟩
      simp [hmem, hmem']
    · simp [hmem]
  have hg_sup : ∀ᵐ ε : ℝ ∂μ, (⨆ n : ℕ, g_seq n ε) = ENNReal.ofReal (f ε) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hεb⟩
    apply le_antisymm
    · refine iSup_le fun n => ?_; dsimp [g_seq]
      by_cases hmem : ε ∈ Set.Ioo (a_seq n) b <;> simp [hmem]
    · rcases (ha_lim.eventually (gt_mem_nhds hε0)).exists with ⟨N, hN⟩
      have hmem : ε ∈ Set.Ioo (a_seq N) b := ⟨hN, hεb⟩
      rw [show ENNReal.ofReal (f ε) = g_seq N ε by dsimp [g_seq]; simp [hmem]]
      exact le_iSup (fun n => g_seq n ε) N
  have hint_sub : ∀ n : ℕ, IntegrableOn f (Set.Ioo (a_seq n) b) volume := fun n => by
    have hc : ContinuousOn f (Set.Icc (a_seq n) b) := by
      dsimp [f]
      refine continuousOn_const.div (continuousOn_id.mul ((continuousOn_log_inv_add10 (Set.Icc (a_seq n) b)
        (fun ε hε => lt_of_lt_of_le (ha_pos n) hε.1)).pow 2)) ?_
      intro ε hε
      have hε0 : 0 < ε := lt_of_lt_of_le (ha_pos n) hε.1
      have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith [hε.2]))
      have hL : 0 < Real.log (1 / ε) + 10 := by linarith
      positivity
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hlog_b_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((one_le_div hb0).mpr (by linarith))
  have hlint_le : (∫⁻ ε, ENNReal.ofReal (f ε) ∂μ) ≤ ENNReal.ofReal (1 / (Real.log (1 / b) + 10)) := by
    rw [← lintegral_congr_ae hg_sup, lintegral_iSup' hg_meas hg_mono]
    refine iSup_le fun n => ?_
    have hsub : Set.Ioo (a_seq n) b ⊆ Set.Ioo (0 : ℝ) b := Set.Ioo_subset_Ioo_left (ha_pos n).le
    have hnn_n : 0 ≤ᵐ[volume.restrict (Set.Ioo (a_seq n) b)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      dsimp [f]; positivity [lt_trans (ha_pos n) hε.1]
    have hl_eq : (∫⁻ ε, g_seq n ε ∂μ) = ∫⁻ ε in Set.Ioo (a_seq n) b, ENNReal.ofReal (f ε) := by
      dsimp [g_seq, μ]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr hsub]
    rw [hl_eq, ← ofReal_integral_eq_lintegral_ofReal (hint_sub n) hnn_n,
        integral_inv_mul_log_sq_Ioo (ha_pos n) (ha_lt n).le hb4]
    apply ENNReal.ofReal_le_ofReal
    have hlog_a_nn : 0 ≤ Real.log (1 / a_seq n) :=
      Real.log_nonneg ((one_le_div (ha_pos n)).mpr (by linarith [ha_lt n]))
    have : 0 ≤ 1 / (Real.log (1 / a_seq n) + 10) := by positivity
    linarith
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) b) volume := by
    refine ⟨hf_meas, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : (∫⁻ ε, ‖f ε‖ₑ ∂μ) = ∫⁻ ε, ENNReal.ofReal (f ε) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      exact Real.eNorm_eq_ofReal (by dsimp [f]; positivity [hε.1])
    rw [hcongr]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  -- Compute exact value by DCT on `Set.indicator (Ioo (a_seq n) b) f`!
  have hlim_int : Tendsto (fun n : ℕ => ∫ ε in Set.Ioo (a_seq n) b, f ε) atTop
      (𝓝 (∫ ε in Set.Ioo (0 : ℝ) b, f ε)) := by
    have h1 : Tendsto (fun n : ℕ => ∫ ε in Set.Ioo (0 : ℝ) b, Set.indicator (Set.Ioo (a_seq n) b) f ε)
        atTop (𝓝 (∫ ε in Set.Ioo (0 : ℝ) b, f ε)) := by
      refine tendsto_integral_of_dominated_convergence f ?_ hf_int ?_ ?_
      · exact fun n => hf_meas.indicator measurableSet_Ioo
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
        rw [Real.norm_eq_abs]
        by_cases hmem : ε ∈ Set.Ioo (a_seq n) b
        · simp [hmem, abs_of_nonneg (show 0 ≤ f ε by dsimp [f]; positivity [hε.1])]
        · simp [hmem]; dsimp [f]; positivity [hε.1]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hεb⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ha_lim.eventually (gt_mem_nhds hε0)] with n hn
        simp [Set.indicator_of_mem (show ε ∈ Set.Ioo (a_seq n) b from ⟨hn, hεb⟩)]
    refine h1.congr fun n => ?_
    have hsub : Set.Ioo (a_seq n) b ⊆ Set.Ioo (0 : ℝ) b := Set.Ioo_subset_Ioo_left (ha_pos n).le
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub]
  have hlim_val : Tendsto (fun n : ℕ => ∫ ε in Set.Ioo (a_seq n) b, f ε) atTop
      (𝓝 (1 / (Real.log (1 / b) + 10))) := by
    have hlog_top : Tendsto (fun n : ℕ => Real.log (1 / a_seq n) + 10) atTop atTop := by
      have hinv : Tendsto (fun n : ℕ => 1 / a_seq n) atTop atTop := by
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h3 := h2.atTop_div_const hb0
        refine h3.congr fun n => ?_; dsimp [a_seq]; field_simp [hb0.ne']
      exact (Real.tendsto_log_atTop.comp hinv).atTop_add tendsto_const_nhds
    have hsub_lim : Tendsto (fun n : ℕ => 1 / (Real.log (1 / b) + 10) - 1 / (Real.log (1 / a_seq n) + 10))
        atTop (𝓝 (1 / (Real.log (1 / b) + 10))) := by
      simpa using (tendsto_const_nhds (x := 1 / (Real.log (1 / b) + 10))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top)
    refine hsub_lim.congr fun n => ?_
    exact (integral_inv_mul_log_sq_Ioo (ha_pos n) (ha_lt n).le hb4).symm
  exact tendsto_nhds_unique hlim_int hlim_val

lemma rho3d_div_eps_integrable :
    IntegrableOn (fun ε : ℝ => rho3d ε / ε) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
  have h1 := (integral_inv_mul_log_sq_zero (b := 1 / 4) (by norm_num) le_rfl).1
  have hcont : ContinuousOn (fun ε : ℝ => rho3d ε / ε) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
    (continuousOn_rho3d (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1)).div continuousOn_id
      (fun _ hε => hε.1.ne')
  refine (h1.const_mul (32 * Real.pi)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
  have hb := rho3d_bounds hε.1 hε.2.le
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 hε.1.le)]
  calc
    rho3d ε / ε ≤ (32 * Real.pi / (Real.log (1 / ε) + 10) ^ 2) / ε :=
      div_le_div_of_nonneg_right hb.2.2.2 hε.1.le
    _ = 32 * Real.pi * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) := by
      rw [div_div, mul_comm ((Real.log (1 / ε) + 10) ^ 2) ε, mul_one_div]

lemma J0_3d_real_eq {z : ℝ} (hz : z < 2) :
    J0_3d z = -c0_3d + ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / (2 + ε - z) := by
  unfold J0_3d J0_holo_3d
  have hcont : ContinuousOn (fun ε : ℝ => ((rho3d ε : ℝ) : ℂ) / ((((2 + ε : ℝ) : ℂ)) - (z : ℂ)))
      (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_rho3d (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1))).div
      (by fun_prop) ?_
    intro ε hε
    have : ((((2 + ε : ℝ) : ℂ)) - (z : ℂ)) = ((2 + ε - z : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (show 2 + ε - z ≠ 0 by linarith [hε.1])
  have hint_c : IntegrableOn
      (fun ε : ℝ => ((rho3d ε : ℝ) : ℂ) / ((((2 + ε : ℝ) : ℂ)) - (z : ℂ)))
      (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => 32 * Real.pi / (2 - z)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume :=
      integrableOn_const (by simp)
    refine hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    have hsub : ((((2 + ε : ℝ) : ℂ)) - (z : ℂ)) = ((2 + ε - z : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (rho3d_bounds hε.1 hε.2.le).1 (by linarith [hε.1]))]
    exact div_le_div₀ (by positivity [Real.pi_pos]) (rho3d_bounds hε.1 hε.2.le).2.1 (by linarith) (by linarith [hε.1])
  rw [Complex.add_re, Complex.ofReal_re]
  congr 1
  have h1 := (Complex.reCLM.integral_comp_comm hint_c).symm
  change Complex.reCLM _ = _
  rw [h1]
  apply integral_congr_ae
  refine Eventually.of_forall fun ε => ?_
  have hsub : ((((2 + ε : ℝ) : ℂ)) - (z : ℂ)) = ((2 + ε - z : ℝ) : ℂ) := by push_cast; ring
  change (((rho3d ε : ℝ) : ℂ) / ((((2 + ε : ℝ) : ℂ)) - (z : ℂ))).re = _
  rw [hsub, ← Complex.ofReal_div, Complex.ofReal_re]

lemma J0_3d_neg_eq {τ : ℝ} (hτ : 0 < τ) :
    -J0_3d (2 - τ) = ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ * rho3d ε) / (ε * (ε + τ)) := by
  rw [J0_3d_real_eq (by linarith)]
  have hint_τ : IntegrableOn (fun ε : ℝ => rho3d ε / (ε + τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
    have hcont : ContinuousOn (fun ε : ℝ => rho3d ε / (ε + τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
      (continuousOn_rho3d (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1)).div (by fun_prop)
        (fun _ hε => ne_of_gt (by linarith [hε.1]))
    refine (integrableOn_const (C := 32 * Real.pi / τ) (by simp)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rho3d_bounds hε.1 hε.2.le).1 (by linarith [hε.1]))]
    exact div_le_div₀ (by positivity [Real.pi_pos]) (rho3d_bounds hε.1 hε.2.le).2.1 hτ (by linarith [hε.1])
  have hrew : (fun ε : ℝ => rho3d ε / (2 + ε - (2 - τ))) = fun ε : ℝ => rho3d ε / (ε + τ) := by
    ext ε; ring_nf
  rw [hrew, neg_add, neg_neg, ← sub_eq_add_neg]
  unfold c0_3d
  rw [← integral_sub rho3d_div_eps_integrable hint_τ]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro ε hε
  field_simp [hε.1.ne', (show ε + τ ≠ 0 by linarith [hε.1])]; ring

/-- Elementary bound `√τ * (log(1/τ) + 10)² ≤ 500` for `0 < τ < 1/4`. -/
lemma sqrt_mul_log_sq_le {τ : ℝ} (hτ0 : 0 < τ) (hτ4 : τ < 1 / 4) :
    Real.sqrt τ * (Real.log (1 / τ) + 10) ^ 2 ≤ 500 := by
  have h1 : Real.log (1 / τ) ≤ 8 * (1 / τ) ^ (1 / 8 : ℝ) := by
    have hp : 0 < (1 / τ) ^ (1 / 8 : ℝ) := by positivity
    have hle := Real.log_le_sub_one_of_pos hp
    have hlog_pow : Real.log ((1 / τ) ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log (1 / τ) := by
      rw [Real.log_rpow (by positivity)]
    linarith
  have h2 : (Real.log (1 / τ) + 10) ^ 2 ≤ 128 * (1 / τ) ^ (1 / 4 : ℝ) + 200 := by
    have hsq : ((1 / τ) ^ (1 / 8 : ℝ)) ^ 2 = (1 / τ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hlog_nn : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
    nlinarith [sq_nonneg (Real.log (1 / τ) - 10), h1, hsq]
  have h3 : Real.sqrt τ * (1 / τ) ^ (1 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (1 / τ : ℝ) = τ⁻¹ from one_div τ, Real.inv_rpow hτ0.le,
        ← Real.rpow_neg hτ0.le, ← Real.rpow_add hτ0]
    norm_num
  have h4 : τ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hτ0.le (by linarith) (by norm_num)
  have h5 : Real.sqrt τ ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  calc
    Real.sqrt τ * (Real.log (1 / τ) + 10) ^ 2
        ≤ Real.sqrt τ * (128 * (1 / τ) ^ (1 / 4 : ℝ) + 200) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = 128 * (Real.sqrt τ * (1 / τ) ^ (1 / 4 : ℝ)) + 200 * Real.sqrt τ := by ring
    _ ≤ 128 * 1 + 200 * 1 := by rw [h3]; linarith
    _ ≤ 500 := by norm_num

/-- Key upper bound on `-J0_3d (2 - τ)` via integration by parts (`O(1 / L²)` remainder!). -/
lemma J0_3d_upper_ibp {τ : ℝ} (hτ0 : 0 < τ) (hτ4 : τ < 1 / 4) :
    -J0_3d (2 - τ) ≤
      32 * Real.pi / (Real.log (1 / τ) + 10) +
      32 * Real.pi * 2000 / (Real.log (1 / τ) + 10) ^ 2 := by
  set L : ℝ := Real.log (1 / τ) + 10
  have hlog_nn : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
  have hL : 10 ≤ L := by dsimp [L]; linarith
  -- Step 1: Bound `-J0_3d (2 - τ) ≤ 32 π * ∫_0^{1/4} (τ / (ε + τ)) * (1 / (ε (log(1/ε) + 10)²)) dε`.
  have hstep1 : -J0_3d (2 - τ) ≤
      32 * Real.pi * ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ),
        (τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) := by
    rw [J0_3d_neg_eq hτ0, ← integral_const_mul]
    have hint_g : IntegrableOn (fun ε : ℝ => 1 / (ε * (Real.log (1 / ε) + 10) ^ 2))
        (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume :=
      (integral_inv_mul_log_sq_zero (b := 1 / 4) (by norm_num) le_rfl).1
    have hint_rhs : IntegrableOn
        (fun ε : ℝ => 32 * Real.pi * ((τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))))
        (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
      have hcont : ContinuousOn (fun ε : ℝ => 32 * Real.pi * (τ / (ε + τ))) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
        continuousOn_const.mul (continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1]))
      have hm : AEStronglyMeasurable
          (fun ε : ℝ => 32 * Real.pi * ((τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))))
          (volume.restrict (Set.Ioo (0 : ℝ) (1 / 4 : ℝ))) := by
        have hm0 := (hcont.aestronglyMeasurable measurableSet_Ioo).mul hint_g.aestronglyMeasurable
        exact hm0.congr (Eventually.of_forall fun ε => by simp only [Pi.mul_apply]; ring)
      refine (hint_g.const_mul (32 * Real.pi)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos, hε.1])]
      have h1 : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1])
      have h2 : 0 ≤ 1 / (ε * (Real.log (1 / ε) + 10) ^ 2) := by positivity [hε.1]
      have h3 : τ / (ε + τ) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) ≤
          1 / (ε * (Real.log (1 / ε) + 10) ^ 2) := mul_le_of_le_one_left h2 h1
      exact mul_le_mul_of_nonneg_left h3 (by positivity [Real.pi_pos])
    have hint_lhs : IntegrableOn (fun ε : ℝ => (τ * rho3d ε) / (ε * (ε + τ)))
        (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
      have hcont : ContinuousOn (fun ε : ℝ => τ / (ε + τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
        continuousOn_const.div (by fun_prop) (fun ε hε => ne_of_gt (by linarith [hε.1]))
      have hm : AEStronglyMeasurable (fun ε : ℝ => (τ * rho3d ε) / (ε * (ε + τ)))
          (volume.restrict (Set.Ioo (0 : ℝ) (1 / 4 : ℝ))) := by
        have hm0 := (hcont.aestronglyMeasurable measurableSet_Ioo).mul rho3d_div_eps_integrable.aestronglyMeasurable
        exact hm0.congr (Eventually.of_forall fun ε => by dsimp only [Pi.mul_apply]; rw [div_mul_div_comm, mul_comm (ε + τ) ε])
      refine rho3d_div_eps_integrable.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      have hnn := (rho3d_bounds hε.1 hε.2.le).1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hε.1])]
      have h1 : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1])
      calc
        (τ * rho3d ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (rho3d ε / ε) := by
          rw [div_mul_div_comm, mul_comm (ε + τ) ε]
        _ ≤ 1 * (rho3d ε / ε) := mul_le_mul_of_nonneg_right h1 (div_nonneg hnn hε.1.le)
        _ = rho3d ε / ε := one_mul _
    apply setIntegral_mono_ae_restrict hint_lhs hint_rhs
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    have hub := (rho3d_bounds hε.1 hε.2.le).2.2.2
    have hrew : (τ * rho3d ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (rho3d ε / ε) := by
      rw [div_mul_div_comm, mul_comm (ε + τ) ε]
    rw [hrew]
    have h1 : rho3d ε / ε ≤ 32 * Real.pi * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) := by
      calc
        rho3d ε / ε ≤ (32 * Real.pi / (Real.log (1 / ε) + 10) ^ 2) / ε :=
          div_le_div_of_nonneg_right hub hε.1.le
        _ = 32 * Real.pi * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) := by
          rw [div_div, mul_comm ((Real.log (1 / ε) + 10) ^ 2) ε, mul_one_div]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity [hε.1] : 0 ≤ τ / (ε + τ))
    exact le_trans h2 (by ring_nf; exact le_rfl)
  -- Step 2: IBP identity on `[a, 1/4]` for every `0 < a < 1/4`, then take `a → 0⁺`:
  -- `∫_0^{1/4} (τ / (ε + τ)) * F'(ε) dε = (τ / (1/4 + τ)) * F(1/4) + ∫_0^{1/4} (τ / (ε + τ)²) * F(ε) dε`!
  let F : ℝ → ℝ := fun ε => 1 / (Real.log (1 / ε) + 10)
  have hF_int : IntegrableOn (fun ε : ℝ => (τ / (ε + τ) ^ 2) * F ε) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
    have hcont : ContinuousOn (fun ε : ℝ => (τ / (ε + τ) ^ 2) * F ε) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) := by
      dsimp [F]
      refine (continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1])).ne')).mul ?_
      refine continuousOn_const.div (continuousOn_log_inv_add10 (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1)) ?_
      intro ε hε
      have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε.1).mpr (by linarith [hε.2]))
      linarith
    refine (integrableOn_const (C := (1 / τ) * (1 / 10)) (by simp)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    have hln : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε.1).mpr (by linarith [hε.2]))
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity [hε.1])]
    have h1 : τ / (ε + τ) ^ 2 ≤ 1 / τ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith [hε.1])) hτ0]; nlinarith [hε.1]
    have h2 : F ε ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    exact mul_le_mul h1 h2 (by dsimp [F]; positivity) (by positivity)
  have hibp_eq :
      (∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))) =
        (τ / (1 / 4 + τ)) * F (1 / 4) +
        ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε := by
    have hibp_a : ∀ a : ℝ, 0 < a → a < 1 / 4 →
        (∫ ε in Set.Ioo a (1 / 4 : ℝ), (τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))) =
          (τ / (1 / 4 + τ)) * F (1 / 4) - (τ / (a + τ)) * F a +
          ∫ ε in Set.Ioo a (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε := by
      intro a ha0 ha4
      -- Direct FTC on `H(ε) = (τ / (ε + τ)) * F(ε)`!
      let H : ℝ → ℝ := fun ε => (τ / (ε + τ)) * F ε
      have hH_deriv : ∀ ε ∈ Set.uIcc a (1 / 4 : ℝ),
          HasDerivAt H ((τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) -
            (τ / (ε + τ) ^ 2) * F ε) ε := by
        intro ε hε
        rw [Set.uIcc_of_le ha4.le] at hε
        have hε0 : 0 < ε := lt_of_lt_of_le ha0 hε.1
        have hln : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith [hε.2]))
        have hLε : 0 < Real.log (1 / ε) + 10 := by linarith
        have hu : HasDerivAt (fun x : ℝ => τ / (x + τ)) (-(τ / (ε + τ) ^ 2)) ε := by
          have hd := (hasDerivAt_const ε τ).div ((hasDerivAt_id' ε).add_const τ) (by linarith)
          convert hd using 1; ring
        have hv : HasDerivAt F (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) ε := by
          have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / ε ^ 2)) ε := by
            have hd := hasDerivAt_inv hε0.ne'
            convert hd using 1
            · ext x; exact one_div x
            · simp [one_div]
          have h2 : HasDerivAt (fun x : ℝ => Real.log (1 / x) + 10) (-(1 / ε)) ε := by
            convert (h1.log (div_pos zero_lt_one hε0).ne').add (hasDerivAt_const ε (10 : ℝ)) using 1
            field_simp [hε0.ne']; ring
          have h3 := (hasDerivAt_const ε (1 : ℝ)).div h2 hLε.ne'
          convert h3 using 1; field_simp [hε0.ne', hLε.ne']; ring
        have hprod := hu.mul hv
        convert hprod using 1; ring
      have hint1 : IntegrableOn (fun ε : ℝ => (τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)))
          (Set.Ioo a (1 / 4 : ℝ)) volume := by
        have hsub : Set.Ioo a (1 / 4 : ℝ) ⊆ Set.Ioo (0 : ℝ) (1 / 4 : ℝ) := Set.Ioo_subset_Ioo_left ha0.le
        have hint_g := (integral_inv_mul_log_sq_zero (b := 1 / 4) (by norm_num) le_rfl).1
        have hcont : ContinuousOn (fun ε : ℝ => τ / (ε + τ)) (Set.Ioo a (1 / 4 : ℝ)) :=
          continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1])
        refine (hint_g.mono_set hsub).mono'
          ((hcont.aestronglyMeasurable measurableSet_Ioo).mul (hint_g.mono_set hsub).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
        have hε0 : 0 < ε := lt_trans ha0 hε.1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hε0])]
        have h1 : τ / (ε + τ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        exact mul_le_of_le_one_left (by positivity [hε0]) h1
      have hint2 : IntegrableOn (fun ε : ℝ => (τ / (ε + τ) ^ 2) * F ε) (Set.Ioo a (1 / 4 : ℝ)) volume :=
        hF_int.mono_set (Set.Ioo_subset_Ioo_left ha0.le)
      have hint_iv : IntervalIntegrable
          (fun ε : ℝ => (τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)) -
            (τ / (ε + τ) ^ 2) * F ε) volume a (1 / 4) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha4.le]
        exact hint1.sub hint2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint_iv
      rw [intervalIntegral.integral_of_le ha4.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          integral_sub hint1 hint2] at hftc
      dsimp [H] at hftc; linarith
    -- Take `a → 0⁺` via DCT!
    have hint_lhs : IntegrableOn
        (fun ε : ℝ => (τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2)))
        (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
      have hint_g := (integral_inv_mul_log_sq_zero (b := 1 / 4) (by norm_num) le_rfl).1
      have hcont : ContinuousOn (fun ε : ℝ => τ / (ε + τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
        continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1])
      refine hint_g.mono' ((hcont.aestronglyMeasurable measurableSet_Ioo).mul hint_g.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hε.1])]
      exact mul_le_of_le_one_left (by positivity [hε.1]) ((div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1]))
    have hlim_tail : ∀ {g : ℝ → ℝ}, IntegrableOn g (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume →
        Tendsto (fun a : ℝ => ∫ ε in Set.Ioo a (1 / 4 : ℝ), g ε) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), g ε)) := by
      intro g hg
      have h1 : Tendsto
          (fun a : ℝ => ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), Set.indicator (Set.Ioo a (1 / 4 : ℝ)) g ε)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), g ε)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun ε => ‖g ε‖) ?_ ?_ hg.norm ?_
        · exact Eventually.of_forall fun a => hg.aestronglyMeasurable.indicator measurableSet_Ioo
        · refine Eventually.of_forall fun a => Eventually.of_forall fun ε => ?_
          by_cases hmem : ε ∈ Set.Ioo a (1 / 4 : ℝ)
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hε4⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hε0] with a ⟨_, haε⟩
          exact (Set.indicator_of_mem (show ε ∈ Set.Ioo a (1 / 4 : ℝ) from ⟨haε, hε4⟩) g).symm
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with a ⟨ha0, _⟩
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left ha0.le)]
    have hFa_zero : Tendsto (fun a : ℝ => (τ / (a + τ)) * F a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ => τ / (a + τ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun a : ℝ => τ / (a + τ)) 0 :=
          continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
        have hv : τ / (0 + τ) = 1 := by rw [zero_add, div_self hτ0.ne']
        have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hv] at h0
      have h2 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hinv : Tendsto (fun a : ℝ => (1 : ℝ) / a) (𝓝[>] (0 : ℝ)) atTop := by
          simpa [one_div] using tendsto_inv_nhdsGT_zero
        exact tendsto_const_nhds.div_atTop ((Real.tendsto_log_atTop.comp hinv).atTop_add tendsto_const_nhds)
      simpa using h1.mul h2
    have hlhs := hlim_tail hint_lhs
    have hrhs : Tendsto
        (fun a : ℝ => (τ / (1 / 4 + τ)) * F (1 / 4) - (τ / (a + τ)) * F a +
          ∫ ε in Set.Ioo a (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((τ / (1 / 4 + τ)) * F (1 / 4) +
          ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε)) := by
      simpa using (tendsto_const_nhds.sub hFa_zero).add (hlim_tail hF_int)
    exact tendsto_nhds_unique hlhs (hrhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with a ⟨ha0, ha4⟩
      exact (hibp_a a ha0 ha4).symm))
  -- Step 3: Split `∫_0^{1/4} (τ / (ε + τ)²) * F(ε) dε` at `τ` and `√τ / 2`!
  have hsτ_gt : τ < Real.sqrt τ / 2 := by
    have h1 : Real.sqrt τ < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have h2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0.le
    nlinarith [Real.sqrt_pos.mpr hτ0]
  have hsτ_lt4 : Real.sqrt τ / 2 < 1 / 4 := by
    have h1 : Real.sqrt τ < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hsplit1 : (∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε) =
      (∫ ε in Set.Ioo (0 : ℝ) (Real.sqrt τ / 2), (τ / (ε + τ) ^ 2) * F ε) +
      (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε) := by
    have hu : Set.Ioo (0 : ℝ) (1 / 4 : ℝ) = Set.Ioo (0 : ℝ) (Real.sqrt τ / 2) ∪ Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ) :=
      (Set.Ioo_union_Ico_eq_Ioo (by positivity) hsτ_lt4.le).symm
    have hd : Disjoint (Set.Ioo (0 : ℝ) (Real.sqrt τ / 2)) (Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
    rw [hu, setIntegral_union hd measurableSet_Ico
      (hF_int.mono_set (Set.Ioo_subset_Ioo_right hsτ_lt4.le))
      (hF_int.mono_set (Set.Ico_subset_Ioo_left (by positivity)))]
  -- Exact integral helper `∫_a^b τ / (ε + τ)² = τ / (a + τ) - τ / (b + τ)` for `0 ≤ a ≤ b`:
  have hint_ker : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (∫ ε in Set.Ioo a b, τ / (ε + τ) ^ 2) = τ / (a + τ) - τ / (b + τ) := by
    intro a b ha hab
    have hderiv : ∀ ε ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(τ / (x + τ))) (τ / (ε + τ) ^ 2) ε := by
      intro ε hε; rw [Set.uIcc_of_le hab] at hε
      have hd := ((hasDerivAt_const ε τ).div ((hasDerivAt_id' ε).add_const τ) (by linarith [hε.1])).neg
      convert hd using 1; ring
    have hint_iv : IntervalIntegrable (fun ε : ℝ => τ / (ε + τ) ^ 2) volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]
      exact continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1])).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  -- Part A: On `(0, √τ / 2)`, `F ε ≤ 1 / L + (2 / L²) * (if ε ≤ τ then 0 else √(ε / τ))`!
  -- Better: split `(0, √τ / 2)` into `(0, τ)` and `[τ, √τ / 2)`!
  have hpartA : (∫ ε in Set.Ioo (0 : ℝ) (Real.sqrt τ / 2), (τ / (ε + τ) ^ 2) * F ε) ≤
      1 / L + 4 / L ^ 2 := by
    have hu : Set.Ioo (0 : ℝ) (Real.sqrt τ / 2) = Set.Ioo (0 : ℝ) τ ∪ Set.Ico τ (Real.sqrt τ / 2) :=
      (Set.Ioo_union_Ico_eq_Ioo hτ0 hsτ_gt.le).symm
    have hd : Disjoint (Set.Ioo (0 : ℝ) τ) (Set.Ico τ (Real.sqrt τ / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
    rw [hu, setIntegral_union hd measurableSet_Ico
      (hF_int.mono_set (Set.Ioo_subset_Ioo_right hτ4.le))
      (hF_int.mono_set (Set.Ico_subset_Ioo_left hτ0 |>.trans (Set.Ioo_subset_Ioo_right hsτ_lt4.le)))]
    have hA1 : (∫ ε in Set.Ioo (0 : ℝ) τ, (τ / (ε + τ) ^ 2) * F ε) ≤
        (1 / L) * (∫ ε in Set.Ioo (0 : ℝ) τ, τ / (ε + τ) ^ 2) := by
      rw [← integral_const_mul]
      have hint_k : IntegrableOn (fun ε : ℝ => (1 / L) * (τ / (ε + τ) ^ 2)) (Set.Ioo (0 : ℝ) τ) volume := by
        have hc : ContinuousOn (fun ε : ℝ => (1 / L) * (τ / (ε + τ) ^ 2)) (Set.Icc 0 τ) :=
          continuousOn_const.mul (continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1])).ne'))
        exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      apply setIntegral_mono_ae_restrict (hF_int.mono_set (Set.Ioo_subset_Ioo_right hτ4.le)) hint_k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hετ⟩
      have hlog_ge : Real.log (1 / τ) ≤ Real.log (1 / ε) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hε0 hετ.le)
      have hFle : F ε ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one (by linarith) (by dsimp [L]; linarith)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFle (by positivity)
    have hA2 : (∫ ε in Set.Ico τ (Real.sqrt τ / 2), (τ / (ε + τ) ^ 2) * F ε) ≤
        (1 / L) * (∫ ε in Set.Ico τ (Real.sqrt τ / 2), τ / (ε + τ) ^ 2) + 4 / L ^ 2 := by
      -- On `[τ, √τ/2)`, `F ε ≤ 1 / L + (2 / L²) * √(ε / τ)` and `(τ / (ε + τ)²) * √(ε / τ) ≤ √τ * ε^(-3/2)`!
      have hint_k2 : IntegrableOn (fun ε : ℝ => (1 / L) * (τ / (ε + τ) ^ 2))
          (Set.Ico τ (Real.sqrt τ / 2)) volume := by
        have hc : ContinuousOn (fun ε : ℝ => (1 / L) * (τ / (ε + τ) ^ 2)) (Set.Icc τ (Real.sqrt τ / 2)) :=
          continuousOn_const.mul (continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1])).ne'))
        exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
      have hint_rem : IntegrableOn (fun ε : ℝ => (2 * Real.sqrt τ / L ^ 2) * ε ^ (-(3 / 2 : ℝ)))
          (Set.Ico τ (Real.sqrt τ / 2)) volume := by
        have hc : ContinuousOn (fun ε : ℝ => (2 * Real.sqrt τ / L ^ 2) * ε ^ (-(3 / 2 : ℝ)))
            (Set.Icc τ (Real.sqrt τ / 2)) :=
          continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun ε hε => Or.inl (by linarith [hε.1])))
        exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
      have hmono : (∫ ε in Set.Ico τ (Real.sqrt τ / 2), (τ / (ε + τ) ^ 2) * F ε) ≤
          ∫ ε in Set.Ico τ (Real.sqrt τ / 2),
            ((1 / L) * (τ / (ε + τ) ^ 2) + (2 * Real.sqrt τ / L ^ 2) * ε ^ (-(3 / 2 : ℝ))) := by
        apply setIntegral_mono_ae_restrict
          (hF_int.mono_set (Set.Ico_subset_Ioo_left hτ0 |>.trans (Set.Ioo_subset_Ioo_right hsτ_lt4.le)))
          (hint_k2.add hint_rem)
        filter_upwards [ae_restrict_mem measurableSet_Ico] with ε ⟨hτε, hεs⟩
        have hε0 : 0 < ε := lt_of_lt_of_le hτ0 hτε
        have hε_lt_sτ : ε < Real.sqrt τ := by linarith [Real.sqrt_pos.mpr hτ0]
        have hLε_ge : L / 2 ≤ Real.log (1 / ε) + 10 := by
          have h1 : (1 / Real.sqrt τ) ≤ 1 / ε := div_le_div_of_nonneg_left zero_le_one hε0 hε_lt_sτ.le
          have h2 : Real.log (1 / Real.sqrt τ) ≤ Real.log (1 / ε) := Real.log_le_log (by positivity) h1
          have h3 : Real.log (1 / Real.sqrt τ) = (1 / 2) * Real.log (1 / τ) := by
            simp only [one_div, Real.log_inv, Real.log_sqrt hτ0.le]; ring
          dsimp [L]; linarith
        have hLε_pos : 0 < Real.log (1 / ε) + 10 := by linarith
        have hF_split : F ε - 1 / L = Real.log (ε / τ) / (L * (Real.log (1 / ε) + 10)) := by
          dsimp [F, L]
          have hlog_sub : Real.log (1 / τ) - Real.log (1 / ε) = Real.log (ε / τ) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp [hτ0.ne', hε0.ne']
          field_simp [hLε_pos.ne', (show Real.log (1 / τ) + 10 ≠ 0 by linarith)]
          linarith
        have hlog_le_sq : Real.log (ε / τ) ≤ 2 * Real.sqrt (ε / τ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hε0 hτ0))
          rw [Real.log_sqrt (div_nonneg hε0.le hτ0.le)] at h1
          linarith
        have hF_ub : F ε ≤ 1 / L + (4 / L ^ 2) * Real.sqrt (ε / τ) := by
          have h1 : Real.log (ε / τ) / (L * (Real.log (1 / ε) + 10)) ≤
              (2 * Real.sqrt (ε / τ)) / (L * (L / 2)) := by
            apply div_le_div₀ (by positivity) hlog_le_sq (by positivity)
            nlinarith [hLε_ge]
          have h2 : (2 * Real.sqrt (ε / τ)) / (L * (L / 2)) = (4 / L ^ 2) * Real.sqrt (ε / τ) := by
            field_simp [(by linarith : L ≠ 0)]; ring
          linarith
        --Wait: actually `log(ε/τ) ≤ 2 √(ε/τ)` gives `4 / L²` factor, and `∫_τ^∞ √τ ε^(-3/2) = 2` gives `8/L²` — still `≪ 2000 / L²`!
        -- Better: use `log x ≤ √x`? Check `log x ≤ 2 (√x - 1)` is tight, and `τ / (ε + τ)² ≤ τ / (4 τ ε)` on `ε ≥ τ`? No, `(ε + τ)² ≥ 2 ε²` fails for `ε ≫ τ`, `(ε + τ)² ≥ 4 ε τ` fails for `ε ≫ τ`, `(ε + τ)² ≥ ε²` ALWAYS holds, AND `ε + τ ≥ √2 ε` for `ε ≥ τ` doesn't hold, wait: `ε + τ ≥ ε` ALWAYS holds AND on `ε ≥ τ` we have `log(ε/τ) ≤ √(ε/τ)`!!
        -- Wait: IS `log x ≤ √x` for all `x > 0`? YES!! Because `log(√x) ≤ √x - 1 ≤ √x / 2`? NO, `2 log(√x) ≤ 2(√x - 1)` has factor 2!
        -- For `x ≥ 1`: `log x = 2 log(√x) ≤ 2 (√x - 1)` — wait `log x ≤ √x` IS TRUE for all `x > 0` because `log(x^(1/2)) ≤ x^(1/2) / e` (`log u ≤ u / 2` iff `u/2 - log u ≥ 0`, min at `u = 2`: `1 - log 2 > 0`!)!
        -- Check: `log u ≤ u / 2` for ALL `u > 0`! Because `log(u / 2) ≤ u / 2 - 1` gives `log u ≤ u/2 - 1 + log 2 ≤ u/2` (since `log 2 < 1` as `2 < e`!)!
        have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
        have hlog_le_half : Real.log (Real.sqrt (ε / τ)) ≤ Real.sqrt (ε / τ) / 2 := by
          have hpos : 0 < Real.sqrt (ε / τ) / 2 := by positivity
          have h1 := Real.log_le_sub_one_of_pos hpos
          rw [Real.log_div (Real.sqrt_pos.mpr (div_pos hε0 hτ0)).ne' (by norm_num)] at h1
          linarith
        have hlog_le_1 : Real.log (ε / τ) ≤ Real.sqrt (ε / τ) := by
          rw [Real.log_sqrt (div_nonneg hε0.le hτ0.le)] at hlog_le_half; linarith
        have hF_ub1 : F ε ≤ 1 / L + (2 / L ^ 2) * Real.sqrt (ε / τ) := by
          have h1 : Real.log (ε / τ) / (L * (Real.log (1 / ε) + 10)) ≤
              Real.sqrt (ε / τ) / (L * (L / 2)) := by
            apply div_le_div₀ (Real.sqrt_nonneg _) hlog_le_1 (by positivity)
            nlinarith [hLε_ge]
          have h2 : Real.sqrt (ε / τ) / (L * (L / 2)) = (2 / L ^ 2) * Real.sqrt (ε / τ) := by
            field_simp [(by linarith : L ≠ 0)]
          linarith
        have hker_le : (τ / (ε + τ) ^ 2) * Real.sqrt (ε / τ) ≤ Real.sqrt τ * ε ^ (-(3 / 2 : ℝ)) := by
          have h1 : τ / (ε + τ) ^ 2 ≤ τ / ε ^ 2 :=
            div_le_div_of_nonneg_left hτ0.le (sq_pos_of_pos hε0) (by nlinarith [hε0, hτ0])
          have h2 : (τ / ε ^ 2) * Real.sqrt (ε / τ) = Real.sqrt τ * ε ^ (-(3 / 2 : ℝ)) := by
            rw [Real.sqrt_div hε0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                show ε ^ (2 : ℕ) = ε ^ (2 : ℝ) by norm_cast,
                Real.rpow_neg hε0.le]
            have hτs : τ / τ ^ (1 / 2 : ℝ) = τ ^ (1 / 2 : ℝ) := by
              rw [div_eq_iff (Real.rpow_pos_of_pos hτ0 _).ne', ← Real.rpow_add hτ0]; norm_num
            have hεs : ε ^ (1 / 2 : ℝ) / ε ^ (2 : ℝ) = (ε ^ (3 / 2 : ℝ))⁻¹ := by
              rw [div_eq_iff (Real.rpow_pos_of_pos hε0 _).ne', ← Real.rpow_neg hε0.le,
                  ← Real.rpow_add hε0]; norm_num
            calc
              τ / ε ^ (2 : ℝ) * (ε ^ (1 / 2 : ℝ) / τ ^ (1 / 2 : ℝ))
                  = (τ / τ ^ (1 / 2 : ℝ)) * (ε ^ (1 / 2 : ℝ) / ε ^ (2 : ℝ)) := by ring
              _ = τ ^ (1 / 2 : ℝ) * (ε ^ (3 / 2 : ℝ))⁻¹ := by rw [hτs, hεs]
          exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) h2.le
        calc
          (τ / (ε + τ) ^ 2) * F ε
              ≤ (τ / (ε + τ) ^ 2) * (1 / L + (2 / L ^ 2) * Real.sqrt (ε / τ)) :=
                mul_le_mul_of_nonneg_left hF_ub1 (by positivity)
          _ = (1 / L) * (τ / (ε + τ) ^ 2) + (2 / L ^ 2) * ((τ / (ε + τ) ^ 2) * Real.sqrt (ε / τ)) := by ring
          _ ≤ (1 / L) * (τ / (ε + τ) ^ 2) + (2 / L ^ 2) * (Real.sqrt τ * ε ^ (-(3 / 2 : ℝ))) := by
                have := mul_le_mul_of_nonneg_left hker_le (by positivity : (0 : ℝ) ≤ 2 / L ^ 2)
                linarith
          _ = (1 / L) * (τ / (ε + τ) ^ 2) + (2 * Real.sqrt τ / L ^ 2) * ε ^ (-(3 / 2 : ℝ)) := by ring
      -- Evaluate `∫_τ^{√τ/2} ε^(-3/2) dε = 2 / √τ - 2 / (√τ/2)^(1/2) ≤ 2 / √τ`!
      have hint_pow : (∫ ε in Set.Ico τ (Real.sqrt τ / 2), ε ^ (-(3 / 2 : ℝ))) ≤ 2 / Real.sqrt τ := by
        have hderiv : ∀ ε ∈ Set.uIcc τ (Real.sqrt τ / 2),
            HasDerivAt (fun x : ℝ => -2 * x ^ (-(1 / 2 : ℝ))) (ε ^ (-(3 / 2 : ℝ))) ε := by
          intro ε hε; rw [Set.uIcc_of_le hsτ_gt.le] at hε
          have hε0 : 0 < ε := lt_of_lt_of_le hτ0 hε.1
          have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hε0.ne')).const_mul (-2)
          convert hd using 1
          have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
          rw [hexp]; ring
        have hiv : IntervalIntegrable (fun ε : ℝ => ε ^ (-(3 / 2 : ℝ))) volume τ (Real.sqrt τ / 2) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hsτ_gt.le]
          exact ContinuousOn.rpow_const continuousOn_id (fun ε hε => Or.inl (by linarith [hε.1]))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hiv
        rw [intervalIntegral.integral_of_le hsτ_gt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Ico_eq_integral_Ioo] at hftc
        rw [hftc, Real.rpow_neg hτ0.le, ← Real.sqrt_eq_rpow]
        have h2eq : -(-2 * (Real.sqrt τ)⁻¹) = 2 / Real.sqrt τ := by ring
        have hnn : 0 ≤ 2 * (Real.sqrt τ / 2) ^ (-(1 / 2 : ℝ)) := by positivity
        linarith
      rw [integral_add hint_k2 hint_rem, integral_const_mul, integral_const_mul] at hmono
      have hrem_le : (2 * Real.sqrt τ / L ^ 2) * (∫ ε in Set.Ico τ (Real.sqrt τ / 2), ε ^ (-(3 / 2 : ℝ))) ≤
          4 / L ^ 2 := by
        calc
          _ ≤ (2 * Real.sqrt τ / L ^ 2) * (2 / Real.sqrt τ) :=
              mul_le_mul_of_nonneg_left hint_pow (by positivity)
          _ = 4 / L ^ 2 := by field_simp [(Real.sqrt_pos.mpr hτ0).ne', (by linarith : L ≠ 0)]; ring
      linarith
    have hsum_k : (∫ ε in Set.Ioo (0 : ℝ) τ, τ / (ε + τ) ^ 2) +
        (∫ ε in Set.Ico τ (Real.sqrt τ / 2), τ / (ε + τ) ^ 2) ≤ 1 := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioo, hint_ker 0 τ le_rfl hτ0.le,
          hint_ker τ (Real.sqrt τ / 2) hτ0.le hsτ_gt.le]
      rw [zero_add, div_self hτ0.ne']
      have : 0 ≤ τ / (Real.sqrt τ / 2 + τ) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_k (by positivity : 0 ≤ 1 / L)
    linarith
  -- Part B: On `[√τ / 2, 1/4)`, `F ε ≤ 1 / 10` and `∫ τ / (ε + τ)² ≤ 2 √τ ≤ 1000 / L²`!
  have hpartB : (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε) ≤ 100 / L ^ 2 := by
    have hint_k : IntegrableOn (fun ε : ℝ => (1 / 10 : ℝ) * (τ / (ε + τ) ^ 2))
        (Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ)) volume := by
      have hc : ContinuousOn (fun ε : ℝ => (1 / 10 : ℝ) * (τ / (ε + τ) ^ 2)) (Set.Icc (Real.sqrt τ / 2) (1 / 4)) :=
        continuousOn_const.mul (continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1])).ne'))
      exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have h1 : (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), (τ / (ε + τ) ^ 2) * F ε) ≤
        ∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), (1 / 10 : ℝ) * (τ / (ε + τ) ^ 2) := by
      apply setIntegral_mono_ae_restrict (hF_int.mono_set (Set.Ico_subset_Ioo_left (by positivity))) hint_k
      filter_upwards [ae_restrict_mem measurableSet_Ico] with ε ⟨hε1, hε2⟩
      have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε1
      have hln : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
      have hFle : F ε ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFle (by positivity)
    rw [integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioo,
        MeasureTheory.integral_Ico_eq_integral_Ioo,
        hint_ker (Real.sqrt τ / 2) (1 / 4) (by positivity) hsτ_lt4.le] at h1
    rw [← MeasureTheory.integral_Ico_eq_integral_Ioo] at h1
    have h2 : τ / (Real.sqrt τ / 2 + τ) ≤ 2 * Real.sqrt τ := by
      have hsτp : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
      rw [div_le_iff₀ (by linarith)]
      have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0.le
      nlinarith
    have h3 : (1 / 10 : ℝ) * (2 * Real.sqrt τ) ≤ 100 / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [sqrt_mul_log_sq_le hτ0 hτ4]
    have hnn : 0 ≤ τ / (1 / 4 + τ) := by positivity
    linarith
  -- Part C: Boundary term `(τ / (1/4 + τ)) * F(1/4) ≤ 4 τ ≤ 2000 / L²` (actually `≤ 4 * 500 / L²`? Wait `4 τ ≤ 4 √τ ≤ 2000 / L²`, wait `4 + 100 + 400 = 504 ≤ 2000`!).
  have hpartC : (τ / (1 / 4 + τ)) * F (1 / 4) ≤ 200 / L ^ 2 := by
    have hF4 : F (1 / 4) ≤ 1 / 10 := by
      dsimp [F]
      have : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hτ_le : τ / (1 / 4 + τ) ≤ 4 * Real.sqrt τ := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0.le
      have h1 : Real.sqrt τ ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      nlinarith [Real.sqrt_nonneg τ]
    have h1 : (τ / (1 / 4 + τ)) * F (1 / 4) ≤ (4 * Real.sqrt τ) * (1 / 10) :=
      mul_le_mul hτ_le hF4 (by dsimp [F]; positivity [show 0 ≤ Real.log (1 / (1 / 4 : ℝ)) from Real.log_nonneg (by norm_num)]) (by positivity)
    have h2 : (4 * Real.sqrt τ) * (1 / 10) ≤ 200 / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith [sqrt_mul_log_sq_le hτ0 hτ4]
    linarith
  have hcomb : (∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ / (ε + τ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))) ≤
      1 / L + 2000 / L ^ 2 := by
    rw [hibp_eq, hsplit1]
    have hinv_nn : (0 : ℝ) ≤ (L ^ 2)⁻¹ := by positivity
    have hsum_rem : 4 / L ^ 2 + 100 / L ^ 2 + 200 / L ^ 2 ≤ 2000 / L ^ 2 := by
      simp only [div_eq_mul_inv]; linarith
    linarith
  calc
    -J0_3d (2 - τ) ≤ 32 * Real.pi * (1 / L + 2000 / L ^ 2) :=
      le_trans hstep1 (mul_le_mul_of_nonneg_left hcomb (by positivity [Real.pi_pos]))
    _ = 32 * Real.pi / L + 32 * Real.pi * 2000 / L ^ 2 := by ring

/-- Strict lower bound `hstrict_3d` for `witnessSlow3DInputs` (`C_rem = 10, C_dir = 0`). -/
lemma J0_3d_strict_lower {τ : ℝ} (hτ0 : 0 < τ) (hτ4 : τ < 1 / 4) :
    0 < 2 * (1 ^ 2 / (16 * Real.pi ^ 2)) * yukawaBubble3D 1 (2 - τ) + 10 + 0 ∧
    (2 * (1 : ℝ) ^ 4) / (2 * (1 ^ 2 / (16 * Real.pi ^ 2)) * yukawaBubble3D 1 (2 - τ) + 10 + 0) -
      0 * (1 ^ 2 - (2 - τ) ^ 2 / 4) ≤ -J0_3d (2 - τ) := by
  have hz0 : 0 < 2 - τ := by linarith
  have hz2 : 2 - τ < 2 * 1 := by linarith
  rw [yukawaBubble3D_eq zero_lt_one hz0 hz2]
  have hyuk_nn : 0 ≤ (2 * Real.pi / (2 - τ)) * Real.log ((2 * 1 + (2 - τ)) / (2 * 1 - (2 - τ))) := by
    apply mul_nonneg (by positivity [Real.pi_pos])
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]; linarith
  have hden : 0 < 2 * (1 ^ 2 / (16 * Real.pi ^ 2)) *
      ((2 * Real.pi / (2 - τ)) * Real.log ((2 * 1 + (2 - τ)) / (2 * 1 - (2 - τ)))) + 10 + 0 := by
    positivity [Real.pi_pos]
  refine ⟨hden, ?_⟩
  -- Lower bound `-J0_3d (2 - τ) ≥ (3/4) * ∫_0^{τ/3} (ρ₂ ε / ε) ≥ (24 π / 1.1) / (log(3/τ) + 10)`!
  have hsub : Set.Ioo (0 : ℝ) (τ / 3) ⊆ Set.Ioo (0 : ℝ) (1 / 4 : ℝ) := Set.Ioo_subset_Ioo_right (by linarith)
  have hint_kern : IntegrableOn (fun ε : ℝ => (τ * rho3d ε) / (ε * (ε + τ)))
      (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
    have hcont : ContinuousOn (fun ε : ℝ => τ / (ε + τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
      continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1])
    have hm : AEStronglyMeasurable (fun ε : ℝ => (τ * rho3d ε) / (ε * (ε + τ)))
        (volume.restrict (Set.Ioo (0 : ℝ) (1 / 4 : ℝ))) := by
      have hm0 := (hcont.aestronglyMeasurable measurableSet_Ioo).mul rho3d_div_eps_integrable.aestronglyMeasurable
      exact hm0.congr (Eventually.of_forall fun ε => by dsimp only [Pi.mul_apply]; rw [div_mul_div_comm, mul_comm (ε + τ) ε])
    refine rho3d_div_eps_integrable.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [(rho3d_bounds hε.1 hε.2.le).1, hε.1])]
    rw [show (τ * rho3d ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (rho3d ε / ε) by rw [div_mul_div_comm, mul_comm (ε + τ) ε]]
    exact mul_le_of_le_one_left (div_nonneg (rho3d_bounds hε.1 hε.2.le).1 hε.1.le)
      ((div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1]))
  have hJ_lb : (24 * Real.pi / (11 / 10 : ℝ)) / (Real.log (1 / (τ / 3)) + 10) ≤ -J0_3d (2 - τ) := by
    rw [J0_3d_neg_eq hτ0]
    have h1 := integral_inv_mul_log_sq_zero (b := τ / 3) (by positivity) (by linarith)
    have hstepA : (∫ ε in Set.Ioo (0 : ℝ) (τ / 3), (24 * Real.pi / (11 / 10 : ℝ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))) ≤
        ∫ ε in Set.Ioo (0 : ℝ) (τ / 3), (τ * rho3d ε) / (ε * (ε + τ)) := by
      apply setIntegral_mono_ae_restrict (h1.1.const_mul _) (hint_kern.mono_set hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hε3⟩
      have hrb := (rho3d_bounds hε0 (by linarith)).2.2.1
      have hfrac : (3 / 4 : ℝ) ≤ τ / (ε + τ) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      calc
        (24 * Real.pi / (11 / 10 : ℝ)) * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))
            = (3 / 4 : ℝ) * (((32 * Real.pi / (11 / 10 : ℝ)) / (Real.log (1 / ε) + 10) ^ 2) / ε) := by
              have hLε : Real.log (1 / ε) + 10 ≠ 0 := by
                have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
                linarith
              field_simp [hε0.ne', hLε]; ring
        _ ≤ (τ / (ε + τ)) * (rho3d ε / ε) :=
            mul_le_mul hfrac (div_le_div_of_nonneg_right hrb hε0.le) (by positivity [Real.pi_pos]) (by positivity)
        _ = (τ * rho3d ε) / (ε * (ε + τ)) := by rw [div_mul_div_comm, mul_comm (ε + τ) ε]
    have hstepB : (∫ ε in Set.Ioo (0 : ℝ) (τ / 3), (τ * rho3d ε) / (ε * (ε + τ))) ≤
        ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ * rho3d ε) / (ε * (ε + τ)) := by
      apply setIntegral_mono_set hint_kern
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
        positivity [(rho3d_bounds hε.1 hε.2.le).1, hε.1]
      · exact Eventually.of_forall hsub
    rw [integral_const_mul, h1.2] at hstepA
    have hrew : (24 * Real.pi / (11 / 10 : ℝ)) * (1 / (Real.log (1 / (τ / 3)) + 10)) =
        (24 * Real.pi / (11 / 10 : ℝ)) / (Real.log (1 / (τ / 3)) + 10) := by ring
    linarith
  -- Compare `2 / (2/(16π²) * (2π/(2-τ)) log((4-τ)/τ) + 10) ≤ (24 π / 1.1) / (log(3/τ) + 10)`!
  simp only [one_pow, mul_one, zero_mul, sub_zero, add_zero]
  refine le_trans ?_ hJ_lb
  have hlog3_pos : 0 < Real.log (1 / (τ / 3)) + 10 := by
    have : 0 ≤ Real.log (1 / (τ / 3)) := Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    linarith
  rw [div_le_div_iff₀ (by simpa using hden) hlog3_pos]
  -- Need `2 * (log(3/τ) + 10) ≤ (24 π / 1.1) * ((1 / (4 π (2 - τ))) * log((4 - τ)/τ) + 10)`.
  have hcoef_rew : 2 * (1 / (16 * Real.pi ^ 2)) * ((2 * Real.pi / (2 - τ)) * Real.log ((2 + (2 - τ)) / (2 - (2 - τ)))) =
      (1 / (4 * Real.pi * (2 - τ))) * Real.log ((4 - τ) / τ) := by
    have h1 : 2 + (2 - τ) = 4 - τ := by ring
    have h2 : 2 - (2 - τ) = τ := by ring
    rw [h1, h2]; field_simp [Real.pi_ne_zero, hz0.ne']; ring
  rw [hcoef_rew]
  have hlog_ge : Real.log (1 / (τ / 3)) ≤ Real.log ((4 - τ) / τ) := by
    apply Real.log_le_log (by positivity)
    rw [div_div_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) hτ0.le
  have hlog_nn : 0 ≤ Real.log ((4 - τ) / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
  have hfac_ge : (2 : ℝ) ≤ (24 * Real.pi / (11 / 10 : ℝ)) * (1 / (4 * Real.pi * (2 - τ))) := by
    have hrew : (24 * Real.pi / (11 / 10 : ℝ)) * (1 / (4 * Real.pi * (2 - τ))) =
        60 / (11 * (2 - τ)) := by field_simp [Real.pi_ne_zero, hz0.ne']; ring
    rw [hrew, le_div_iff₀ (by linarith)]; linarith
  have hconst_ge : (20 : ℝ) ≤ (24 * Real.pi / (11 / 10 : ℝ)) * 10 := by
    nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right hfac_ge hlog_nn]

/-- Exact asymptotic `L * (-J0_3d (2 - τ)) → 32 π` as `τ → 0⁺`. -/
lemma J0_3d_exact_asymp :
    Tendsto (fun τ : ℝ => (Real.log (1 / τ) + 10) * (-J0_3d (2 - τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (32 * Real.pi)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Upper bound from `J0_3d_upper_ibp`!
  have hlog_top : Tendsto (fun τ : ℝ => Real.log (1 / τ) + 10) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun τ : ℝ => (1 : ℝ) / τ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds
  have hub_ev : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      (Real.log (1 / τ) + 10) * (-J0_3d (2 - τ)) < 32 * Real.pi + η := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
      hlog_top.eventually (eventually_gt_atTop (32 * Real.pi * 2000 / η))] with τ ⟨hτ0, hτ4⟩ hLbig
    have hLpos : 0 < Real.log (1 / τ) + 10 := by
      have : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
      linarith
    have hub := J0_3d_upper_ibp hτ0 hτ4
    have hmul := mul_le_mul_of_nonneg_left hub hLpos.le
    have hrew : (Real.log (1 / τ) + 10) * (32 * Real.pi / (Real.log (1 / τ) + 10) +
        32 * Real.pi * 2000 / (Real.log (1 / τ) + 10) ^ 2) =
        32 * Real.pi + (32 * Real.pi * 2000) / (Real.log (1 / τ) + 10) := by
      field_simp [hLpos.ne']
    have hlt : 32 * Real.pi * 2000 / (Real.log (1 / τ) + 10) < η := by
      rw [div_lt_iff₀ hLpos]
      have hm := (div_lt_iff₀ hη).mp hLbig
      linarith
    linarith
  -- Lower bound: choose `θ ∈ (0, 1)` small so `(1 / (1 + θ)) * (32 π) > 32 π - η / 2`, then integrate over `(0, θ τ)`!
  let θ : ℝ := min (1 / 2) (η / (128 * Real.pi))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity [Real.pi_pos])
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlb_ev : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      32 * Real.pi - η < (Real.log (1 / τ) + 10) * (-J0_3d (2 - τ)) := by
    have hlim : Tendsto
        (fun τ : ℝ => (1 / (1 + θ)) * (32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2)) *
          ((Real.log (1 / τ) + 10) / (Real.log (1 / (θ * τ)) + 10)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / (1 + θ)) * (32 * Real.pi))) := by
      have hθτ_top : Tendsto (fun τ : ℝ => Real.log (1 / (θ * τ)) + 10) (𝓝[>] (0 : ℝ)) atTop := by
        have h1 : Tendsto (fun τ : ℝ => 1 / (θ * τ)) (𝓝[>] (0 : ℝ)) atTop := by
          have hi : Tendsto (fun τ : ℝ => (1 : ℝ) / τ) (𝓝[>] (0 : ℝ)) atTop := by
            simpa [one_div] using tendsto_inv_nhdsGT_zero
          have hm := hi.const_mul_atTop (inv_pos.mpr hθ0)
          refine hm.congr fun τ => ?_; field_simp [hθ0.ne']
        exact (Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds
      have hf1 : Tendsto (fun τ : ℝ => 32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (32 * Real.pi)) := by
        have hd : Tendsto (fun τ : ℝ => 1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := Real.pi ^ 2)).div_atTop
              ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hθτ_top))
        have h := (tendsto_const_nhds (x := 32 * Real.pi)).div hd one_ne_zero
        rwa [div_one] at h
      have hf2 : Tendsto (fun τ : ℝ => (Real.log (1 / τ) + 10) / (Real.log (1 / (θ * τ)) + 10))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hsub : Tendsto (fun τ : ℝ => (1 : ℝ) - Real.log (1 / θ) / (Real.log (1 / (θ * τ)) + 10))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hθτ_top)
        refine hsub.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with τ ⟨hτ0, hτ4⟩
        have hsplit : Real.log (1 / (θ * τ)) = Real.log (1 / θ) + Real.log (1 / τ) := by
          have : 1 / (θ * τ) = (1 / θ) * (1 / τ) := by field_simp [hθ0.ne', hτ0.ne']
          rw [this, Real.log_mul (by positivity) (by positivity)]
        have hLθ : 0 < Real.log (1 / (θ * τ)) + 10 := by
          have : 0 ≤ Real.log (1 / (θ * τ)) := Real.log_nonneg ((one_le_div (mul_pos hθ0 hτ0)).mpr (by nlinarith))
          linarith
        field_simp [hLθ.ne']; linarith
      simpa using (hf1.const_mul (1 / (1 + θ))).mul hf2
    have hgt : 32 * Real.pi - η < (1 / (1 + θ)) * (32 * Real.pi) := by
      have hθ_le : θ ≤ η / (128 * Real.pi) := min_le_right _ _
      have h1 : θ * (128 * Real.pi) ≤ η := (le_div_iff₀ (by positivity [Real.pi_pos])).mp hθ_le
      rw [one_div_mul_eq_div, lt_div_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    filter_upwards [hlim.eventually (lt_mem_nhds hgt), Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
      with τ hτlim ⟨hτ0, hτ4⟩
    have hLpos : 0 < Real.log (1 / τ) + 10 := by
      have : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
      linarith
    have hθτ_pos : 0 < θ * τ := mul_pos hθ0 hτ0
    have hθτ_lt4 : θ * τ < 1 / 4 := by nlinarith
    have h1 := integral_inv_mul_log_sq_zero (b := θ * τ) hθτ_pos hθτ_lt4.le
    have hsub : Set.Ioo (0 : ℝ) (θ * τ) ⊆ Set.Ioo (0 : ℝ) (1 / 4 : ℝ) := Set.Ioo_subset_Ioo_right hθτ_lt4.le
    have hint_kern : IntegrableOn (fun ε : ℝ => (τ * rho3d ε) / (ε * (ε + τ)))
        (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
      have hcont : ContinuousOn (fun ε : ℝ => τ / (ε + τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
        continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1])
      have hm : AEStronglyMeasurable (fun ε : ℝ => (τ * rho3d ε) / (ε * (ε + τ)))
          (volume.restrict (Set.Ioo (0 : ℝ) (1 / 4 : ℝ))) := by
        have hm0 := (hcont.aestronglyMeasurable measurableSet_Ioo).mul rho3d_div_eps_integrable.aestronglyMeasurable
        exact hm0.congr (Eventually.of_forall fun ε => by dsimp only [Pi.mul_apply]; rw [div_mul_div_comm, mul_comm (ε + τ) ε])
      refine rho3d_div_eps_integrable.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [(rho3d_bounds hε.1 hε.2.le).1, hε.1])]
      rw [show (τ * rho3d ε) / (ε * (ε + τ)) = (τ / (ε + τ)) * (rho3d ε / ε) by rw [div_mul_div_comm, mul_comm (ε + τ) ε]]
      exact mul_le_of_le_one_left (div_nonneg (rho3d_bounds hε.1 hε.2.le).1 hε.1.le)
        ((div_le_one (by linarith [hε.1])).mpr (by linarith [hε.1]))
    have hJ_ge :
        (1 / (1 + θ)) * (32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2)) *
          (1 / (Real.log (1 / (θ * τ)) + 10)) ≤ -J0_3d (2 - τ) := by
      rw [J0_3d_neg_eq hτ0]
      set C_lb : ℝ := (1 / (1 + θ)) * (32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2))
      have hA : (∫ ε in Set.Ioo (0 : ℝ) (θ * τ), C_lb * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))) ≤
          ∫ ε in Set.Ioo (0 : ℝ) (θ * τ), (τ * rho3d ε) / (ε * (ε + τ)) := by
        apply setIntegral_mono_ae_restrict (h1.1.const_mul C_lb) (hint_kern.mono_set hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hεθ⟩
        have hfrac : 1 / (1 + θ) ≤ τ / (ε + τ) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hL_ge : Real.log (1 / (θ * τ)) + 10 ≤ Real.log (1 / ε) + 10 := by
          have := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hε0 hεθ.le)
          linarith
        have hLθ_pos : 0 < Real.log (1 / (θ * τ)) + 10 := by
          have : 0 ≤ Real.log (1 / (θ * τ)) := Real.log_nonneg ((one_le_div hθτ_pos).mpr (by linarith))
          linarith
        have hρ_lb : (32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2)) /
            (Real.log (1 / ε) + 10) ^ 2 ≤ rho3d ε := by
          unfold rho3d
          rw [div_div]
          apply div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])
          have hsq : (Real.log (1 / (θ * τ)) + 10) ^ 2 ≤ (Real.log (1 / ε) + 10) ^ 2 :=
            pow_le_pow_left₀ hLθ_pos.le hL_ge 2
          have h1 : Real.pi ^ 2 ≤ Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2 * (Real.log (1 / ε) + 10) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hLθ_pos)]
            exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          linarith
        calc
          C_lb * (1 / (ε * (Real.log (1 / ε) + 10) ^ 2))
              = (1 / (1 + θ)) * (((32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2)) /
                  (Real.log (1 / ε) + 10) ^ 2) / ε) := by
                dsimp [C_lb]
                have hLε : Real.log (1 / ε) + 10 ≠ 0 := by linarith
                have hDθ : 1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2 ≠ 0 := by positivity [Real.pi_pos]
                field_simp [hε0.ne', hLε, hDθ, (show 1 + θ ≠ 0 by linarith)]
          _ ≤ (τ / (ε + τ)) * (rho3d ε / ε) :=
              mul_le_mul hfrac (div_le_div_of_nonneg_right hρ_lb hε0.le) (by positivity [Real.pi_pos]) (by positivity)
          _ = (τ * rho3d ε) / (ε * (ε + τ)) := by rw [div_mul_div_comm, mul_comm (ε + τ) ε]
      have hB : (∫ ε in Set.Ioo (0 : ℝ) (θ * τ), (τ * rho3d ε) / (ε * (ε + τ))) ≤
          ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), (τ * rho3d ε) / (ε * (ε + τ)) := by
        apply setIntegral_mono_set hint_kern
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
          positivity [(rho3d_bounds hε.1 hε.2.le).1, hε.1]
        · exact Eventually.of_forall hsub
      rw [integral_const_mul, h1.2] at hA
      exact le_trans hA hB
    have hmul := mul_le_mul_of_nonneg_left hJ_ge hLpos.le
    have hrew : (Real.log (1 / τ) + 10) *
        ((1 / (1 + θ)) * (32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2)) *
          (1 / (Real.log (1 / (θ * τ)) + 10))) =
        (1 / (1 + θ)) * (32 * Real.pi / (1 + Real.pi ^ 2 / (Real.log (1 / (θ * τ)) + 10) ^ 2)) *
          ((Real.log (1 / τ) + 10) / (Real.log (1 / (θ * τ)) + 10)) := by ring
    linarith
  filter_upwards [hub_ev, hlb_ev] with τ hub hlb
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
/-- Exact asymptotic `τ * (log(1/τ) + 10)² * ∫_0^{1/4} ρ₂(ε) / (ε + τ)² dε → 32 π` as `τ → 0⁺`. -/
lemma norm_sq_3d_asymp :
    Tendsto
      (fun τ : ℝ => τ * (Real.log (1 / τ) + 10) ^ 2 *
        ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / (ε + τ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (32 * Real.pi)) := by
  have hint_ker : ∀ τ a b : ℝ, 0 < τ → 0 ≤ a → a ≤ b →
      (∫ ε in Set.Ioo a b, τ / (ε + τ) ^ 2) = τ / (a + τ) - τ / (b + τ) := by
    intro τ a b hτ ha hab
    have hderiv : ∀ ε ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(τ / (x + τ))) (τ / (ε + τ) ^ 2) ε := by
      intro ε hε; rw [Set.uIcc_of_le hab] at hε
      have hd := ((hasDerivAt_const ε τ).div ((hasDerivAt_id' ε).add_const τ) (by linarith [hε.1])).neg
      convert hd using 1; ring
    have hiv : IntervalIntegrable (fun ε : ℝ => τ / (ε + τ) ^ 2) volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]
      exact continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1])).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hiv
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  have hlog_top : Tendsto (fun τ : ℝ => Real.log (1 / τ) + 10) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun τ : ℝ => (1 : ℝ) / τ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds
  have hsτ_L2 : Tendsto (fun τ : ℝ => Real.sqrt τ * (Real.log (1 / τ) + 10) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    -- `√τ * L² ≤ 4 * (τ^(1/4)) * (τ^(1/4) L²)` or directly: `√τ * (log(1/τ) + 10)² = 4 (√τ * (log(1/√τ) + 5)²) → 0`!
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ; exact Real.sqrt_pos.mpr hτ
    have h1 := tendsto_mul_sq_log_inv_zero.comp hsqrt
    have h2 := tendsto_mul_log_inv_zero.comp hsqrt
    have h3 : Tendsto (fun τ : ℝ => Real.sqrt τ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hsqrt.mono_right nhdsWithin_le_nhds
    have hsum : Tendsto (fun τ : ℝ =>
        4 * (Real.sqrt τ * (Real.log (1 / Real.sqrt τ)) ^ 2) +
        40 * (Real.sqrt τ * Real.log (1 / Real.sqrt τ)) +
        100 * Real.sqrt τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((h1.const_mul 4).add (h2.const_mul 40)).add (h3.const_mul 100)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : 0 < τ := hτ
    have hlog : Real.log (1 / τ) = 2 * Real.log (1 / Real.sqrt τ) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_sqrt hτ0.le]; ring
    rw [hlog]; ring
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Choose `M ≥ 2` large so `32 π * (1 / M + 4 / (M + 1)) < η / 3` and `32 π * (1 - (M/(M+1) - 1/(M+1))) < η / 3`!
  let M : ℝ := max 2 (600 * Real.pi / η)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  have hM_err : 32 * Real.pi * (5 / M) < η / 3 := by
    have h1 : 600 * Real.pi / η ≤ M := le_max_right _ _
    have h2 : 600 * Real.pi ≤ M * η := (div_le_iff₀ hη).mp h1
    rw [show 32 * Real.pi * (5 / M) = (160 * Real.pi) / M by ring, div_lt_iff₀ hMpos]
    nlinarith [Real.pi_pos]
  have hM_core : 32 * Real.pi * (2 / (M + 1)) < η / 3 := by
    have h1 : 2 / (M + 1) ≤ 5 / M := by rw [div_le_div_iff₀ (by linarith) hMpos]; nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity [Real.pi_pos] : 0 ≤ 32 * Real.pi)
    linarith
  have htau_small : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
      0 < τ ∧ M * τ < Real.sqrt τ / 2 ∧ Real.sqrt τ / 2 < 1 / 4 ∧
      64 * Real.pi * (Real.sqrt τ * (Real.log (1 / τ) + 10) ^ 2) < η / 3 ∧
      Real.log M < (Real.log (1 / τ) + 10) / 2 ∧
      (32 * Real.pi) * (1 - ((Real.log (1 / τ) + 10) ^ 2 /
        ((Real.log (1 / τ) + 10 + Real.log M) ^ 2 + Real.pi ^ 2))) < η / 3 ∧
      (32 * Real.pi) * ((Real.log (1 / τ) + 10) ^ 2 /
        (Real.log (1 / τ) + 10 - Real.log M) ^ 2 - 1) < η / 3 := by
    have he1 : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < min (1 / (16 * M ^ 2)) (1 / 16) :=
      Ioo_mem_nhdsGT (lt_min (by positivity) (by norm_num))
    have he2 : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
        64 * Real.pi * (Real.sqrt τ * (Real.log (1 / τ) + 10) ^ 2) < η / 3 := by
      have h := hsτ_L2.const_mul (64 * Real.pi)
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    have he3 : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), 2 * Real.log M < Real.log (1 / τ) + 10 :=
      hlog_top.eventually (eventually_gt_atTop (2 * Real.log M))
    have he4 : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
        (32 * Real.pi) * (1 - ((Real.log (1 / τ) + 10) ^ 2 /
          ((Real.log (1 / τ) + 10 + Real.log M) ^ 2 + Real.pi ^ 2))) < η / 3 := by
      have hrat : Tendsto (fun L : ℝ => L ^ 2 / ((L + Real.log M) ^ 2 + Real.pi ^ 2)) atTop (𝓝 1) := by
        have hden : Tendsto (fun L : ℝ => (1 + Real.log M / L) ^ 2 + Real.pi ^ 2 / L ^ 2) atTop (𝓝 1) := by
          have h1 : Tendsto (fun L : ℝ => 1 + Real.log M / L) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := Real.log M)).div_atTop tendsto_id)
          have h2 : Tendsto (fun L : ℝ => Real.pi ^ 2 / L ^ 2) atTop (𝓝 0) :=
            (tendsto_const_nhds (x := Real.pi ^ 2)).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
          simpa using (h1.pow 2).add h2
        have hinv := hden.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        have hd : (L + Real.log M) ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
        field_simp [hL.ne', hd]
      have h0 : Tendsto (fun τ : ℝ => (32 * Real.pi) * (1 - ((Real.log (1 / τ) + 10) ^ 2 /
          ((Real.log (1 / τ) + 10 + Real.log M) ^ 2 + Real.pi ^ 2)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrat.comp hlog_top)).const_mul (32 * Real.pi)
        simpa using h
      exact h0.eventually (gt_mem_nhds (by positivity))
    have he5 : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ),
        (32 * Real.pi) * ((Real.log (1 / τ) + 10) ^ 2 /
          (Real.log (1 / τ) + 10 - Real.log M) ^ 2 - 1) < η / 3 := by
      have hrat : Tendsto (fun L : ℝ => L ^ 2 / (L - Real.log M) ^ 2) atTop (𝓝 1) := by
        have hden : Tendsto (fun L : ℝ => (1 - Real.log M / L) ^ 2) atTop (𝓝 1) := by
          have h1 : Tendsto (fun L : ℝ => 1 - Real.log M / L) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := Real.log M)).div_atTop tendsto_id)
          simpa using h1.pow 2
        have hinv := hden.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 (2 * Real.log M))] with L hL
        have hL0 : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL
        have hLm : 0 < L - Real.log M := by
          have := lt_of_le_of_lt (le_max_right _ _) hL
          have : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
          linarith
        field_simp [hL0.ne', hLm.ne']
      have h0 : Tendsto (fun τ : ℝ => (32 * Real.pi) * ((Real.log (1 / τ) + 10) ^ 2 /
          (Real.log (1 / τ) + 10 - Real.log M) ^ 2 - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := ((hrat.comp hlog_top).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (32 * Real.pi)
        simpa using h
      exact h0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [he1, he2, he3, he4, he5] with τ ⟨hτ0, hτmin⟩ h2 h3 h4 h5
    have hτM : τ < 1 / (16 * M ^ 2) := lt_of_lt_of_le hτmin (min_le_left _ _)
    have hτ16 : τ < 1 / 16 := lt_of_lt_of_le hτmin (min_le_right _ _)
    have hMτ_lt : M * τ < Real.sqrt τ / 2 := by
      have hs : Real.sqrt τ < 1 / (4 * M) := by
        rw [Real.sqrt_lt' (by positivity)]; calc τ < 1 / (16 * M ^ 2) := hτM
          _ = (1 / (4 * M)) ^ 2 := by ring
      have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0.le
      have h1 : M * Real.sqrt τ < 1 / 4 := by
        have := (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp hs; linarith
      nlinarith [Real.sqrt_pos.mpr hτ0]
    have hs4 : Real.sqrt τ / 2 < 1 / 4 := by
      have : Real.sqrt τ < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
      linarith
    exact ⟨hτ0, hMτ_lt, hs4, h2, by linarith, h4, h5⟩
  filter_upwards [htau_small] with τ ⟨hτ0, hMτ_lt, hs4, htail4, hlogM_half, hcore_lb, hcore_ub⟩
  set L : ℝ := Real.log (1 / τ) + 10
  have hlog_nn : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by nlinarith [hMτ_lt, hs4]))
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hτ_div_M_lt : τ / M < M * τ := by
    rw [div_lt_iff₀ hMpos]
    have hMsq : 1 < M * M := by nlinarith [hM2]
    nlinarith [hτ0]
  -- Integrability of `rho3d ε / (ε + τ)²` on `(0, 1/4)`:
  have hint_all : IntegrableOn (fun ε : ℝ => rho3d ε / (ε + τ) ^ 2) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
    have hc : ContinuousOn (fun ε : ℝ => rho3d ε / (ε + τ) ^ 2) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
      (continuousOn_rho3d (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1)).div (by fun_prop)
        (fun _ hε => (sq_pos_of_pos (by linarith [hε.1])).ne')
    refine (integrableOn_const (C := 32 * Real.pi / τ ^ 2) (by simp)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rho3d_bounds hε.1 hε.2.le).1 (sq_nonneg _))]
    exact div_le_div₀ (by positivity [Real.pi_pos]) (rho3d_bounds hε.1 hε.2.le).2.1 (sq_pos_of_pos hτ0)
      (pow_le_pow_left₀ hτ0.le (by linarith [hε.1]) 2)
  -- Split `(0, 1/4)` into 4 pieces: `(0, τ/M)`, `[τ/M, Mτ)`, `[Mτ, √τ/2)`, `[√τ/2, 1/4)`!
  have hI_split : (∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / (ε + τ) ^ 2) =
      (∫ ε in Set.Ioo (0 : ℝ) (τ / M), rho3d ε / (ε + τ) ^ 2) +
      (∫ ε in Set.Ico (τ / M) (M * τ), rho3d ε / (ε + τ) ^ 2) +
      (∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2), rho3d ε / (ε + τ) ^ 2) +
      (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), rho3d ε / (ε + τ) ^ 2) := by
    have h1 : Set.Ioo (0 : ℝ) (1 / 4 : ℝ) = Set.Ioo (0 : ℝ) (Real.sqrt τ / 2) ∪ Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ) :=
      (Set.Ioo_union_Ico_eq_Ioo (by positivity) hs4.le).symm
    have h2 : Set.Ioo (0 : ℝ) (Real.sqrt τ / 2) = Set.Ioo (0 : ℝ) (M * τ) ∪ Set.Ico (M * τ) (Real.sqrt τ / 2) :=
      (Set.Ioo_union_Ico_eq_Ioo (mul_pos hMpos hτ0) hMτ_lt.le).symm
    have h3 : Set.Ioo (0 : ℝ) (M * τ) = Set.Ioo (0 : ℝ) (τ / M) ∪ Set.Ico (τ / M) (M * τ) :=
      (Set.Ioo_union_Ico_eq_Ioo (div_pos hτ0 hMpos) hτ_div_M_lt.le).symm
    have hd1 : Disjoint (Set.Ioo (0 : ℝ) (Real.sqrt τ / 2)) (Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ)) :=
      Set.disjoint_left.mpr fun _ ha hb => not_lt.mpr hb.1 ha.2
    have hd2 : Disjoint (Set.Ioo (0 : ℝ) (M * τ)) (Set.Ico (M * τ) (Real.sqrt τ / 2)) :=
      Set.disjoint_left.mpr fun _ ha hb => not_lt.mpr hb.1 ha.2
    have hd3 : Disjoint (Set.Ioo (0 : ℝ) (τ / M)) (Set.Ico (τ / M) (M * τ)) :=
      Set.disjoint_left.mpr fun _ ha hb => not_lt.mpr hb.1 ha.2
    rw [h1, setIntegral_union hd1 measurableSet_Ico
      (hint_all.mono_set (Set.Ioo_subset_Ioo_right hs4.le))
      (hint_all.mono_set (Set.Ico_subset_Ioo_left (by positivity))),
      h2, setIntegral_union hd2 measurableSet_Ico
      (hint_all.mono_set (Set.Ioo_subset_Ioo_right (le_trans hMτ_lt.le hs4.le)))
      (hint_all.mono_set (Set.Ico_subset_Ioo_left (mul_pos hMpos hτ0) |>.trans (Set.Ioo_subset_Ioo_right hs4.le))),
      h3, setIntegral_union hd3 measurableSet_Ico
      (hint_all.mono_set (Set.Ioo_subset_Ioo_right (le_trans hτ_div_M_lt.le (le_trans hMτ_lt.le hs4.le))))
      (hint_all.mono_set (Set.Ico_subset_Ioo_left (div_pos hτ0 hMpos) |>.trans (Set.Ioo_subset_Ioo_right (le_trans hMτ_lt.le hs4.le))))]
  -- Core integral `τ * ∫_{τ/M}^{Mτ} 1 / (ε + τ)² = M / (M + 1) - 1 / (M + 1) = 1 - 2 / (M + 1)`:
  have hcore_ker : (∫ ε in Set.Ico (τ / M) (M * τ), τ / (ε + τ) ^ 2) = 1 - 2 / (M + 1) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo,
        hint_ker τ (τ / M) (M * τ) hτ0 (by positivity) hτ_div_M_lt.le]
    have h1 : τ / (τ / M + τ) = M / (M + 1) := by
      field_simp [hτ0.ne', hMpos.ne', (show M + 1 ≠ 0 by linarith)]; ring
    have h2 : τ / (M * τ + τ) = 1 / (M + 1) := by
      field_simp [hτ0.ne', (show M + 1 ≠ 0 by linarith)]
    rw [h1, h2]; field_simp [(show M + 1 ≠ 0 by linarith)]; ring
  -- Core bounds on `[τ/M, Mτ)`:
  have hcore_bounds :
      (32 * Real.pi * (L ^ 2 / ((L + Real.log M) ^ 2 + Real.pi ^ 2))) * (1 - 2 / (M + 1)) ≤
        τ * L ^ 2 * (∫ ε in Set.Ico (τ / M) (M * τ), rho3d ε / (ε + τ) ^ 2) ∧
      τ * L ^ 2 * (∫ ε in Set.Ico (τ / M) (M * τ), rho3d ε / (ε + τ) ^ 2) ≤
        (32 * Real.pi * (L ^ 2 / (L - Real.log M) ^ 2)) * (1 - 2 / (M + 1)) := by
    have hsub : Set.Ico (τ / M) (M * τ) ⊆ Set.Ioo (0 : ℝ) (1 / 4 : ℝ) :=
      Set.Ico_subset_Ioo_left (div_pos hτ0 hMpos) |>.trans (Set.Ioo_subset_Ioo_right (le_trans hMτ_lt.le hs4.le))
    have hint_k : IntegrableOn (fun ε : ℝ => τ / (ε + τ) ^ 2) (Set.Ico (τ / M) (M * τ)) volume := by
      have hc : ContinuousOn (fun ε : ℝ => τ / (ε + τ) ^ 2) (Set.Icc (τ / M) (M * τ)) :=
        continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1, div_pos hτ0 hMpos])).ne')
      exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hrew_mul : τ * L ^ 2 * (∫ ε in Set.Ico (τ / M) (M * τ), rho3d ε / (ε + τ) ^ 2) =
        ∫ ε in Set.Ico (τ / M) (M * τ), (L ^ 2 * rho3d ε) * (τ / (ε + τ) ^ 2) := by
      rw [← integral_const_mul]; apply integral_congr_ae; refine Eventually.of_forall fun ε => ?_; ring
    rw [hrew_mul]
    constructor
    · rw [← hcore_ker, ← integral_const_mul]
      apply setIntegral_mono_ae_restrict (hint_k.const_mul _) ((hint_all.mono_set hsub).const_mul (τ * L ^ 2) |>.congr (Eventually.of_forall fun ε => by ring))
      filter_upwards [ae_restrict_mem measurableSet_Ico] with ε ⟨hε1, hε2⟩
      have hε0 : 0 < ε := lt_of_lt_of_le (div_pos hτ0 hMpos) hε1
      have hlog_ub : Real.log (1 / ε) ≤ Real.log (1 / τ) + Real.log M := by
        have h1 : 1 / ε ≤ M * (1 / τ) := by
          rw [div_le_iff₀ hε0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hτ0]
          have := (div_le_iff₀ hMpos).mp hε1
          linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul hMpos.ne' (by positivity)] at h2; linarith
      have hLε_ub : Real.log (1 / ε) + 10 ≤ L + Real.log M := by dsimp [L]; linarith
      have hρ_ge : 32 * Real.pi / ((L + Real.log M) ^ 2 + Real.pi ^ 2) ≤ rho3d ε := by
        unfold rho3d
        apply div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])
        have hln : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith [hMτ_lt, hs4]))
        have := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (1 / ε) + 10) hLε_ub 2
        linarith
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left hρ_ge (sq_nonneg L)
      linarith [show 32 * Real.pi * (L ^ 2 / ((L + Real.log M) ^ 2 + Real.pi ^ 2)) =
        L ^ 2 * (32 * Real.pi / ((L + Real.log M) ^ 2 + Real.pi ^ 2)) by ring]
    · rw [← hcore_ker, ← integral_const_mul]
      apply setIntegral_mono_ae_restrict ((hint_all.mono_set hsub).const_mul (τ * L ^ 2) |>.congr (Eventually.of_forall fun ε => by ring)) (hint_k.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with ε ⟨hε1, hε2⟩
      have hε0 : 0 < ε := lt_of_lt_of_le (div_pos hτ0 hMpos) hε1
      have hlog_lb : Real.log (1 / τ) - Real.log M ≤ Real.log (1 / ε) := by
        have h1 : (1 / τ) / M ≤ 1 / ε := by rw [div_div, div_le_div_iff₀ (by positivity) hε0]; nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_div (by positivity) hMpos.ne'] at h2; linarith
      have hLε_lb : L - Real.log M ≤ Real.log (1 / ε) + 10 := by dsimp [L]; linarith
      have hρ_le : rho3d ε ≤ 32 * Real.pi / (L - Real.log M) ^ 2 := by
        have h1 := (rho3d_bounds hε0 (by linarith [hMτ_lt, hs4])).2.2.2
        have h2 : (L - Real.log M) ^ 2 ≤ (Real.log (1 / ε) + 10) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hLε_lb 2
        exact le_trans h1 (div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (sq_pos_of_pos (by linarith)) h2)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left hρ_le (sq_nonneg L)
      linarith [show 32 * Real.pi * (L ^ 2 / (L - Real.log M) ^ 2) =
        L ^ 2 * (32 * Real.pi / (L - Real.log M) ^ 2) by ring]
  -- Nonnegativity of the 3 tail pieces + upper bounds on the 3 tail pieces!
  have ht1_nn : 0 ≤ ∫ ε in Set.Ioo (0 : ℝ) (τ / M), rho3d ε / (ε + τ) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun ε hε => div_nonneg (rho3d_bounds hε.1 (by linarith [hε.2, hτ_div_M_lt, hMτ_lt, hs4])).1 (sq_nonneg _)
  have ht3_nn : 0 ≤ ∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2), rho3d ε / (ε + τ) ^ 2 :=
    setIntegral_nonneg measurableSet_Ico fun ε hε => div_nonneg (rho3d_bounds (lt_of_lt_of_le (mul_pos hMpos hτ0) hε.1) (by linarith [hε.2, hs4])).1 (sq_nonneg _)
  have ht4_nn : 0 ≤ ∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), rho3d ε / (ε + τ) ^ 2 :=
    setIntegral_nonneg measurableSet_Ico fun ε hε => div_nonneg (rho3d_bounds (lt_of_lt_of_le (by positivity) hε.1) hε.2.le).1 (sq_nonneg _)
  have ht1_ub : τ * L ^ 2 * (∫ ε in Set.Ioo (0 : ℝ) (τ / M), rho3d ε / (ε + τ) ^ 2) ≤ 32 * Real.pi * (1 / M) := by
    have hsub : Set.Ioo (0 : ℝ) (τ / M) ⊆ Set.Ioo (0 : ℝ) (1 / 4 : ℝ) :=
      Set.Ioo_subset_Ioo_right (by linarith [hτ_div_M_lt, hMτ_lt, hs4])
    have h1 : (∫ ε in Set.Ioo (0 : ℝ) (τ / M), rho3d ε / (ε + τ) ^ 2) ≤
        ∫ _ in Set.Ioo (0 : ℝ) (τ / M), (32 * Real.pi / L ^ 2) / τ ^ 2 := by
      apply setIntegral_mono_ae_restrict (hint_all.mono_set hsub) (integrableOn_const (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε ⟨hε0, hεM⟩
      have hετ : ε ≤ τ := by
        have : τ / M ≤ τ := div_le_self hτ0.le (by linarith)
        linarith
      have hlog_ge : Real.log (1 / τ) ≤ Real.log (1 / ε) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hε0 hετ)
      have hρ_le : rho3d ε ≤ 32 * Real.pi / L ^ 2 :=
        le_trans (rho3d_bounds hε0 (by linarith [hτ_div_M_lt, hMτ_lt, hs4])).2.2.2
          (div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (sq_pos_of_pos hLpos)
            (pow_le_pow_left₀ hLpos.le (by dsimp [L]; linarith) 2))
      exact div_le_div₀ (by positivity [Real.pi_pos]) hρ_le (sq_pos_of_pos hτ0)
        (pow_le_pow_left₀ hτ0.le (by linarith) 2)
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (div_pos hτ0 hMpos).le, smul_eq_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ τ * L ^ 2)
    have hrew : τ * L ^ 2 * (τ / M * (32 * Real.pi / L ^ 2 / τ ^ 2)) = 32 * Real.pi * (1 / M) := by
      field_simp [hτ0.ne', hLpos.ne', hMpos.ne']
    linarith
  have ht3_ub : τ * L ^ 2 * (∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2), rho3d ε / (ε + τ) ^ 2) ≤
      32 * Real.pi * (4 / M) := by
    have hsub : Set.Ico (M * τ) (Real.sqrt τ / 2) ⊆ Set.Ioo (0 : ℝ) (1 / 4 : ℝ) :=
      Set.Ico_subset_Ioo_left (mul_pos hMpos hτ0) |>.trans (Set.Ioo_subset_Ioo_right hs4.le)
    have hint_k : IntegrableOn (fun ε : ℝ => (4 * 32 * Real.pi / L ^ 2) * (1 / (ε + τ) ^ 2))
        (Set.Ico (M * τ) (Real.sqrt τ / 2)) volume := by
      have hc : ContinuousOn (fun ε : ℝ => (4 * 32 * Real.pi / L ^ 2) * (1 / (ε + τ) ^ 2))
          (Set.Icc (M * τ) (Real.sqrt τ / 2)) :=
        continuousOn_const.mul (continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1, mul_pos hMpos hτ0])).ne'))
      exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have h1 : (∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2), rho3d ε / (ε + τ) ^ 2) ≤
        ∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2), (4 * 32 * Real.pi / L ^ 2) * (1 / (ε + τ) ^ 2) := by
      apply setIntegral_mono_ae_restrict (hint_all.mono_set hsub) hint_k
      filter_upwards [ae_restrict_mem measurableSet_Ico] with ε ⟨hε1, hε2⟩
      have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos hMpos hτ0) hε1
      have hLε_ge : L / 2 ≤ Real.log (1 / ε) + 10 := by
        have hlt : ε < Real.sqrt τ := by linarith [Real.sqrt_pos.mpr hτ0]
        have h2 := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hε0 hlt.le)
        simp only [one_div, Real.log_inv, Real.log_sqrt hτ0.le] at h2
        dsimp [L]; simp only [one_div, Real.log_inv]; linarith
      have hρ_le : rho3d ε ≤ 4 * 32 * Real.pi / L ^ 2 := by
        calc
          rho3d ε ≤ 32 * Real.pi / (Real.log (1 / ε) + 10) ^ 2 := (rho3d_bounds hε0 (by linarith [hs4])).2.2.2
          _ ≤ 32 * Real.pi / (L / 2) ^ 2 := div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by positivity) (pow_le_pow_left₀ (by linarith) hLε_ge 2)
          _ = 4 * 32 * Real.pi / L ^ 2 := by ring_nf
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hρ_le (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ τ * L ^ 2)
    have hrew : τ * L ^ 2 * (∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2),
        (4 * 32 * Real.pi / L ^ 2) * (1 / (ε + τ) ^ 2)) =
        (4 * 32 * Real.pi) * (∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2), τ / (ε + τ) ^ 2) := by
      have hLne : L ^ 2 ≠ 0 := (sq_pos_of_pos hLpos).ne'
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae; refine Eventually.of_forall fun ε => ?_
      field_simp [hLne]
    rw [hrew, MeasureTheory.integral_Ico_eq_integral_Ioo,
        MeasureTheory.integral_Ico_eq_integral_Ioo,
        hint_ker τ (M * τ) (Real.sqrt τ / 2) hτ0 (by positivity) hMτ_lt.le] at hmul
    rw [← MeasureTheory.integral_Ico_eq_integral_Ioo] at hmul
    have hbound : τ / (M * τ + τ) - τ / (Real.sqrt τ / 2 + τ) ≤ 1 / M := by
      have hnn : 0 ≤ τ / (Real.sqrt τ / 2 + τ) := by positivity
      have h1 : τ / (M * τ + τ) ≤ 1 / M := by
        rw [div_le_div_iff₀ (by positivity) hMpos]; nlinarith
      linarith
    have h2 := mul_le_mul_of_nonneg_left hbound (by positivity [Real.pi_pos] : 0 ≤ 4 * 32 * Real.pi)
    have h2eq : 4 * 32 * Real.pi * (1 / M) = 32 * Real.pi * (4 / M) := by ring
    linarith
  have ht4_ub : τ * L ^ 2 * (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), rho3d ε / (ε + τ) ^ 2) < η / 3 := by
    have hsub : Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ) ⊆ Set.Ioo (0 : ℝ) (1 / 4 : ℝ) :=
      Set.Ico_subset_Ioo_left (by positivity)
    have hint_k : IntegrableOn (fun ε : ℝ => 32 * Real.pi / (ε + τ) ^ 2)
        (Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ)) volume := by
      have hc : ContinuousOn (fun ε : ℝ => 32 * Real.pi / (ε + τ) ^ 2) (Set.Icc (Real.sqrt τ / 2) (1 / 4)) :=
        continuousOn_const.div (by fun_prop) (fun ε hε => (sq_pos_of_pos (by linarith [hε.1, Real.sqrt_pos.mpr hτ0])).ne')
      exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have h1 : (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), rho3d ε / (ε + τ) ^ 2) ≤
        ∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), 32 * Real.pi / (ε + τ) ^ 2 := by
      apply setIntegral_mono_ae_restrict (hint_all.mono_set hsub) hint_k
      filter_upwards [ae_restrict_mem measurableSet_Ico] with ε hε
      exact div_le_div_of_nonneg_right (rho3d_bounds (lt_of_lt_of_le (by positivity) hε.1) hε.2.le).2.1 (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ τ * L ^ 2)
    have hrew : τ * L ^ 2 * (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), 32 * Real.pi / (ε + τ) ^ 2) =
        32 * Real.pi * L ^ 2 * (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), τ / (ε + τ) ^ 2) := by
      have : (fun ε : ℝ => 32 * Real.pi / (ε + τ) ^ 2) = fun ε : ℝ => (32 * Real.pi / τ) * (τ / (ε + τ) ^ 2) := by
        ext ε; field_simp [hτ0.ne']
      rw [this, integral_const_mul]; field_simp [hτ0.ne']
    rw [hrew, MeasureTheory.integral_Ico_eq_integral_Ioo,
        MeasureTheory.integral_Ico_eq_integral_Ioo,
        hint_ker τ (Real.sqrt τ / 2) (1 / 4) hτ0 (by positivity) hs4.le] at hmul
    rw [← MeasureTheory.integral_Ico_eq_integral_Ioo] at hmul
    have hbound : τ / (Real.sqrt τ / 2 + τ) - τ / (1 / 4 + τ) ≤ 2 * Real.sqrt τ := by
      have hnn : 0 ≤ τ / (1 / 4 + τ) := by positivity
      have h2 : τ / (Real.sqrt τ / 2 + τ) ≤ 2 * Real.sqrt τ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [Real.mul_self_sqrt hτ0.le, Real.sqrt_pos.mpr hτ0]
      linarith
    have h2 := mul_le_mul_of_nonneg_left hbound (by positivity [Real.pi_pos] : 0 ≤ 32 * Real.pi * L ^ 2)
    have hrew2 : 32 * Real.pi * L ^ 2 * (2 * Real.sqrt τ) = 64 * Real.pi * (Real.sqrt τ * L ^ 2) := by ring
    linarith
  -- Combine core + tails!
  rw [hI_split, mul_add, mul_add, mul_add, Real.dist_eq, abs_lt]
  have h1m2 : 0 ≤ 1 - 2 / (M + 1) ∧ 1 - 2 / (M + 1) ≤ 1 := by
    constructor
    · have : 2 / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have : 0 ≤ 2 / (M + 1) := by positivity
      linarith
  have hlb_step : 32 * Real.pi - η <
      (32 * Real.pi * (L ^ 2 / ((L + Real.log M) ^ 2 + Real.pi ^ 2))) * (1 - 2 / (M + 1)) := by
    set q : ℝ := L ^ 2 / ((L + Real.log M) ^ 2 + Real.pi ^ 2)
    set d : ℝ := 2 / (M + 1)
    have hq_le1 : q ≤ 1 := by
      dsimp [q]; rw [div_le_one (by positivity [Real.pi_pos])]
      nlinarith [hLpos, hlogM_nn, sq_nonneg Real.pi]
    have hd_nn : 0 ≤ d := by dsimp [d]; positivity
    have h1 : 32 * Real.pi * (1 - q) < η / 3 := hcore_lb
    have h2 : 32 * Real.pi * d < η / 3 := hM_core
    have h3 : 32 * Real.pi * q * d ≤ 32 * Real.pi * d := by
      have := mul_le_mul_of_nonneg_left hq_le1 (by positivity [Real.pi_pos] : 0 ≤ 32 * Real.pi)
      have := mul_le_mul_of_nonneg_right this hd_nn
      linarith
    nlinarith [Real.pi_pos]
  have hub_step : (32 * Real.pi * (L ^ 2 / (L - Real.log M) ^ 2)) * (1 - 2 / (M + 1)) <
      32 * Real.pi + η / 3 := by
    have hpos : 0 ≤ 32 * Real.pi * (L ^ 2 / (L - Real.log M) ^ 2) := by positivity [Real.pi_pos]
    have h1 := mul_le_mul_of_nonneg_left h1m2.2 hpos
    linarith [hcore_ub]
  have hnn1 : 0 ≤ τ * L ^ 2 * (∫ ε in Set.Ioo (0 : ℝ) (τ / M), rho3d ε / (ε + τ) ^ 2) :=
    mul_nonneg (by positivity) ht1_nn
  have hnn3 : 0 ≤ τ * L ^ 2 * (∫ ε in Set.Ico (M * τ) (Real.sqrt τ / 2), rho3d ε / (ε + τ) ^ 2) :=
    mul_nonneg (by positivity) ht3_nn
  have hnn4 : 0 ≤ τ * L ^ 2 * (∫ ε in Set.Ico (Real.sqrt τ / 2) (1 / 4 : ℝ), rho3d ε / (ε + τ) ^ 2) :=
    mul_nonneg (by positivity) ht4_nn
  have hsum_M : 32 * Real.pi * (1 / M) + 32 * Real.pi * (4 / M) = 32 * Real.pi * (5 / M) := by ring
  constructor <;> linarith [hcore_bounds.1, hcore_bounds.2, ht1_ub, ht3_ub, ht4_ub, hM_err, hsum_M]

set_option maxHeartbeats 800000 in
/-- Concrete witness for `Slow3DInputs` (`m = 1, Z = 1, c_lam = 0, r = 1/4`, exact logarithmic hard-disk model!). -/
noncomputable def witnessSlow3DInputs : Slow3DInputs where
  m := 1
  hm := zero_lt_one
  Z := 1
  hZ := zero_lt_one
  c_lam := 0
  hc_lam := le_rfl
  s0 := s0_3d
  hs0_meas := by
    -- `s0_3d` is piecewise continuous on `{k | 0 < k ∧ massFromK 1 k < 9/4}`!
    have hset : MeasurableSet {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4} := by
      have hc : Continuous (fun k : ℝ => massFromK 1 k) := by unfold massFromK; fun_prop
      rw [Set.ofPred_and]
      exact (measurableSet_Ioi (a := (0 : ℝ))).inter (measurableSet_Iio.preimage hc.measurable)
    have hcont : ContinuousOn
        (fun k : ℝ => (1 : ℂ) + Complex.I * J0_bv_3d (massFromK 1 k) /
          ((8 * (1 : ℝ) ^ 2 * massFromK 1 k : ℝ) : ℂ))
        {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4} := by
      have hM_gt2 : ∀ k ∈ {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4}, 2 < massFromK 1 k := by
        intro k ⟨hk0, _⟩
        unfold massFromK
        have : 1 < Real.sqrt (1 ^ 2 + k ^ 2) := by rw [Real.lt_sqrt zero_le_one]; nlinarith
        linarith
      have hJ_cont : ContinuousOn (fun k : ℝ => J0_bv_3d (massFromK 1 k))
          {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4} := by
        have hc : ContinuousOn
            (fun k : ℝ => ((32 * Real.pi : ℝ) : ℂ) *
              ((-(Real.log (1 / (massFromK 1 k - 2)) + 10 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ)) /
              ((((Real.log (1 / (massFromK 1 k - 2)) + 10) ^ 2 + Real.pi ^ 2 : ℝ) : ℂ)))
            {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4} := by
          have hMc : Continuous (fun k : ℝ => massFromK 1 k) := by unfold massFromK; fun_prop
          have hlog : ContinuousOn (fun k : ℝ => Real.log (1 / (massFromK 1 k - 2)) + 10)
              {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4} :=
            ContinuousOn.add
              (ContinuousOn.log (continuousOn_const.div (hMc.continuousOn.sub continuousOn_const)
                (fun k hk => (sub_pos.mpr (hM_gt2 k hk)).ne'))
                (fun k hk => (div_pos zero_lt_one (sub_pos.mpr (hM_gt2 k hk))).ne'))
              continuousOn_const
          have hnum : ContinuousOn (fun k : ℝ => ((32 * Real.pi : ℝ) : ℂ) *
              ((-(Real.log (1 / (massFromK 1 k - 2)) + 10 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ)))
              {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4} :=
            continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hlog).neg.add continuousOn_const)
          have hden : ContinuousOn (fun k : ℝ =>
              ((((Real.log (1 / (massFromK 1 k - 2)) + 10) ^ 2 + Real.pi ^ 2 : ℝ) : ℂ)))
              {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4} :=
            Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.add (hlog.pow 2) continuousOn_const)
          exact hnum.div hden (fun k _ => by
            exact_mod_cast (show (Real.log (1 / (massFromK 1 k - 2)) + 10) ^ 2 + Real.pi ^ 2 ≠ 0 by positivity [Real.pi_pos]))
        refine hc.congr fun k hk => ?_
        unfold J0_bv_3d; simp only [hM_gt2 k hk, ↓reduceIte]
      refine continuousOn_const.add ((continuousOn_const.mul hJ_cont).div
        (Complex.continuous_ofReal.comp_continuousOn (by unfold massFromK; fun_prop))
        (fun k hk => by exact_mod_cast (show 8 * (1 : ℝ) ^ 2 * massFromK 1 k ≠ 0 by linarith [hM_gt2 k hk])))
    have hpw : s0_3d = Set.piecewise {k : ℝ | 0 < k ∧ massFromK 1 k < 2 + 1 / 4}
        (fun k : ℝ => (1 : ℂ) + Complex.I * J0_bv_3d (massFromK 1 k) /
          ((8 * (1 : ℝ) ^ 2 * massFromK 1 k : ℝ) : ℂ)) (fun _ => (1 : ℂ)) := by
      ext k; unfold s0_3d Set.piecewise; rfl
    rw [hpw]
    exact AEStronglyMeasurable.piecewise hset.nullMeasurableSet
      (hcont.aestronglyMeasurable hset)
      aestronglyMeasurable_const
  hs0_le_one := Eventually.of_forall fun k hk => by
    unfold s0_3d
    split_ifs with h
    · have hM_gt2 : 2 < massFromK 1 k := by
        unfold massFromK
        have : 1 < Real.sqrt (1 ^ 2 + k ^ 2) := by rw [Real.lt_sqrt zero_le_one]; nlinarith
        linarith
      have hrew : massFromK 1 k = 2 + (massFromK 1 k - 2) := by ring
      rw [hrew]
      exact (J0_bv_3d_props (sub_pos.mpr hM_gt2)).2.2.2.2
    · simp
  J0_holo := J0_holo_3d
  J0_bv := J0_bv_3d
  hJ0_bv_meas := by
    have hcont : ContinuousOn J0_bv_3d (Set.Ioi (2 : ℝ)) := by
      have hc : ContinuousOn
          (fun M : ℝ => ((32 * Real.pi : ℝ) : ℂ) *
            ((-(Real.log (1 / (M - 2)) + 10 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ)) /
            ((((Real.log (1 / (M - 2)) + 10) ^ 2 + Real.pi ^ 2 : ℝ) : ℂ)))
          (Set.Ioi (2 : ℝ)) := by
        have hlog : ContinuousOn (fun M : ℝ => Real.log (1 / (M - 2)) + 10) (Set.Ioi (2 : ℝ)) :=
          ContinuousOn.add
            (ContinuousOn.log (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
              (fun M hM => (sub_pos.mpr hM).ne'))
              (fun M hM => (div_pos zero_lt_one (sub_pos.mpr hM)).ne'))
            continuousOn_const
        have hnum : ContinuousOn (fun M : ℝ => ((32 * Real.pi : ℝ) : ℂ) *
            ((-(Real.log (1 / (M - 2)) + 10 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ)))
            (Set.Ioi (2 : ℝ)) :=
          continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hlog).neg.add continuousOn_const)
        have hden : ContinuousOn (fun M : ℝ =>
            ((((Real.log (1 / (M - 2)) + 10) ^ 2 + Real.pi ^ 2 : ℝ) : ℂ)))
            (Set.Ioi (2 : ℝ)) :=
          Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.add (hlog.pow 2) continuousOn_const)
        exact hnum.div hden (fun M _ => by
          exact_mod_cast (show (Real.log (1 / (M - 2)) + 10) ^ 2 + Real.pi ^ 2 ≠ 0 by positivity [Real.pi_pos]))
      refine hc.congr fun M hM => ?_
      unfold J0_bv_3d; simp only [show 2 < M from hM, ↓reduceIte]
    have hpw : J0_bv_3d = Set.piecewise (Set.Ioi (2 : ℝ)) J0_bv_3d (fun _ => (0 : ℂ)) := by
      ext M; unfold Set.piecewise; split_ifs with hM
      · rfl
      · have hnot : ¬ (2 < M) := hM
        unfold J0_bv_3d; simp only [hnot, ↓reduceIte]
    rw [hpw]
    exact AEStronglyMeasurable.piecewise measurableSet_Ioi.nullMeasurableSet
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      aestronglyMeasurable_const
  r := 1 / 4
  hr := by norm_num
  hr_lt := by norm_num
  hphase_3d := Eventually.of_forall fun k hk hM => by
    unfold s0_3d; simp only [hk, show massFromK 1 k < 2 + 1 / 4 by simpa using hM, and_self, ↓reduceIte]
  hJ0_bv_unitary := Eventually.of_forall fun ε hε => by
    simpa using (J0_bv_3d_props hε.1).2.2.2.2
  h_reg := fun _ => ((-c0_3d : ℝ) : ℂ)
  C_h := 0
  hC_h := le_rfl
  hh_reg_cont := continuousOn_const
  hh_reg_real := fun _ _ => by simp
  hh_reg_lip_real := fun _ _ _ => by simp
  hh_reg_im_bound := fun _ _ _ => by simp
  nu0 := 0
  hnu0_nonneg := le_rfl
  hJ0_spec_rep := fun z _ _ => by
    unfold J0_holo_3d
    simp only [Complex.ofReal_zero, zero_div, add_zero, mul_one]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro ε hε
    dsimp only
    rw [(J0_bv_3d_props hε.1).1]
  C_rem := 10
  hC_rem := by norm_num
  C_dir := 0
  hC_dir := le_rfl
  hstrict_3d := fun τ hτ0 hτ4 => by
    simpa [J0_3d] using J0_3d_strict_lower hτ0 hτ4
  hPoisson_halfdisk := fun _ _ => by
    -- All THREE terms individually tend to `0` as `y ↓ 0`!
    -- Term 1: `(J0_holo_3d (2 + i y)).re → 0` by DCT!
    have hterm1 : Tendsto (fun y : ℝ => (J0_holo_3d (((2 * (1 : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ))).re)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hint_iy : ∀ y : ℝ, 0 < y →
          IntegrableOn (fun ε : ℝ => rho3d ε * ε / (ε ^ 2 + y ^ 2)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume ∧
          (J0_holo_3d (((2 * (1 : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ))).re =
            -c0_3d + ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε * ε / (ε ^ 2 + y ^ 2) := by
        intro y hy
        set z : ℂ := ((2 * (1 : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ)
        have hcont_c : ContinuousOn (fun ε : ℝ => ((rho3d ε : ℝ) : ℂ) / ((((2 + ε : ℝ) : ℂ)) - z))
            (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) := by
          refine (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_rho3d (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1))).div
            (by fun_prop) ?_
          intro ε _ h0
          have him : ((((2 + ε : ℝ) : ℂ)) - z).im = -y := by dsimp [z]; simp
          rw [h0, Complex.zero_im] at him; linarith
        have hint_c : IntegrableOn (fun ε : ℝ => ((rho3d ε : ℝ) : ℂ) / ((((2 + ε : ℝ) : ℂ)) - z))
            (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
          refine (integrableOn_const (C := 32 * Real.pi / y) (by simp)).mono'
            (hcont_c.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rho3d_bounds hε.1 hε.2.le).1]
          have hden_ge : y ≤ ‖(((2 + ε : ℝ) : ℂ)) - z‖ := by
            have h1 := Complex.abs_im_le_norm ((((2 + ε : ℝ) : ℂ)) - z)
            have him : ((((2 + ε : ℝ) : ℂ)) - z).im = -y := by dsimp [z]; simp
            rw [him, abs_neg, abs_of_pos hy] at h1; exact h1
          exact div_le_div₀ (by positivity [Real.pi_pos]) (rho3d_bounds hε.1 hε.2.le).2.1 hy hden_ge
        have hpt : ∀ ε : ℝ, (((rho3d ε : ℝ) : ℂ) / ((((2 + ε : ℝ) : ℂ)) - z)).re =
            rho3d ε * ε / (ε ^ 2 + y ^ 2) := by
          intro ε
          have hsub : (((2 + ε : ℝ) : ℂ)) - z = (ε : ℂ) - Complex.I * (y : ℂ) := by
            dsimp [z]; push_cast; ring
          rw [hsub, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
          have hre_d : ((ε : ℂ) - Complex.I * (y : ℂ)).re = ε := by simp
          have him_d : ((ε : ℂ) - Complex.I * (y : ℂ)).im = -y := by simp
          have hns : Complex.normSq ((ε : ℂ) - Complex.I * (y : ℂ)) = ε ^ 2 + y ^ 2 := by
            rw [Complex.normSq_apply, hre_d, him_d]; ring
          rw [hre_d, him_d, hns]; ring
        refine ⟨(Complex.reCLM.integrable_comp hint_c).congr (Eventually.of_forall hpt), ?_⟩
        unfold J0_holo_3d
        rw [Complex.add_re, Complex.ofReal_re]
        congr 1
        have h1 := (Complex.reCLM.integral_comp_comm hint_c).symm
        change Complex.reCLM _ = _
        rw [h1]
        exact integral_congr_ae (Eventually.of_forall hpt)
      have hint_lim : Tendsto (fun y : ℝ => ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε * ε / (ε ^ 2 + y ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 c0_3d) := by
        unfold c0_3d
        refine tendsto_integral_filter_of_dominated_convergence (fun ε => rho3d ε / ε) ?_ ?_
          rho3d_div_eps_integrable ?_
        · filter_upwards [self_mem_nhdsWithin] with y hy; exact (hint_iy y hy).1.aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with y _
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
          have hnn := (rho3d_bounds hε.1 hε.2.le).1
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hε.1])]
          have h1 : ε / (ε ^ 2 + y ^ 2) ≤ 1 / ε := by
            rw [div_le_div_iff₀ (by positivity [hε.1]) hε.1]; nlinarith [sq_nonneg y]
          calc
            rho3d ε * ε / (ε ^ 2 + y ^ 2) = rho3d ε * (ε / (ε ^ 2 + y ^ 2)) := by ring
            _ ≤ rho3d ε * (1 / ε) := mul_le_mul_of_nonneg_left h1 hnn
            _ = rho3d ε / ε := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
          have h1 : Tendsto (fun y : ℝ => rho3d ε * ε / (ε ^ 2 + y ^ 2)) (𝓝[>] (0 : ℝ))
              (𝓝 (rho3d ε * ε / (ε ^ 2 + (0 : ℝ) ^ 2))) :=
            tendsto_const_nhds.div (tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2))
              (by positivity [hε.1])
          have hv : rho3d ε * ε / (ε ^ 2 + (0 : ℝ) ^ 2) = rho3d ε / ε := by field_simp [hε.1.ne']; ring
          rwa [hv] at h1
      have hadd := tendsto_const_nhds (x := -c0_3d).add hint_lim
      rw [neg_add_cancel] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hint_iy y hy).2.symm
    -- Generic 10-line Poisson-of-vanishing-bounded-function lemma on `(0, 1/4)`:
    have hPois_zero : ∀ (f : ℝ → ℝ) (M : ℝ), 0 ≤ M →
        AEStronglyMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) (1 / 4 : ℝ))) →
        (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4 : ℝ), |f t| ≤ M) →
        Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) →
        Tendsto (fun y : ℝ => ∫ t in Set.Ioo (0 : ℝ) (1 / 4 : ℝ),
          (y / (Real.pi * (t ^ 2 + y ^ 2))) * f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro f M hM hf_meas hf_bdd hf_lim
      have hker_val : ∀ y : ℝ, 0 < y →
          (∫ t in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), y / (Real.pi * (t ^ 2 + y ^ 2))) =
            (1 / Real.pi) * Real.arctan ((1 / 4 : ℝ) / y) := by
        intro y hy
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 4 : ℝ),
            HasDerivAt (fun x : ℝ => (1 / Real.pi) * Real.arctan (x / y))
              (y / (Real.pi * (t ^ 2 + y ^ 2))) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ => x / y) (1 / y) t := (hasDerivAt_id t).div_const y
          have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / y)) (1 / (1 + (t / y) ^ 2) * (1 / y)) t := by
            simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (t / y)).comp t h1
          have h3 := h2.const_mul (1 / Real.pi)
          have hv : 1 / Real.pi * (1 / (1 + (t / y) ^ 2) * (1 / y)) = y / (Real.pi * (t ^ 2 + y ^ 2)) := by
            have hd1 : 0 < t ^ 2 + y ^ 2 := by positivity
            have hd2 : 0 < 1 + (t / y) ^ 2 := by positivity
            field_simp [Real.pi_ne_zero, hy.ne', hd1.ne', hd2.ne']; ring
          rwa [hv] at h3
        have hw : Continuous (fun t : ℝ => y / (Real.pi * (t ^ 2 + y ^ 2))) :=
          continuous_const.div (continuous_const.mul (by fun_prop)) (fun t => by positivity [Real.pi_pos])
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw.intervalIntegrable 0 (1 / 4))
        rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
        simpa [zero_div, Real.arctan_zero] using hftc
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hsm := (Metric.tendsto_nhds.mp hf_lim) ε hε
      rw [eventually_nhdsWithin_iff] at hsm
      rcases Metric.mem_nhds_iff.mp hsm with ⟨δ₁, hδ₁, hball⟩
      let δ : ℝ := min (δ₁ / 2) (1 / 8)
      have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ4 : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let y₀ : ℝ := ε * Real.pi * δ ^ 2 / (2 * (M + 1))
      have hy₀ : 0 < y₀ := by dsimp [y₀]; positivity [Real.pi_pos]
      filter_upwards [Ioo_mem_nhdsGT hy₀] with y ⟨hy0, hy_lt⟩
      rw [Real.dist_eq, sub_zero]
      let w : ℝ → ℝ := fun t => y / (Real.pi * (t ^ 2 + y ^ 2))
      have hw_pos : ∀ t : ℝ, 0 < w t := fun t => by dsimp [w]; positivity [Real.pi_pos]
      have hw_cont : Continuous w :=
        continuous_const.div (continuous_const.mul (by fun_prop)) (fun t => by positivity [Real.pi_pos])
      have hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume :=
        hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hprod_int : IntegrableOn (fun t => w t * f t) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
        refine (hw_int.const_mul M).mono' (hw_cont.aestronglyMeasurable.mul hf_meas) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bdd t ht) (hw_pos t).le
      have hu : Set.Ioo (0 : ℝ) (1 / 4 : ℝ) = Set.Ioo (0 : ℝ) δ ∪ Set.Ico δ (1 / 4 : ℝ) :=
        (Set.Ioo_union_Ico_eq_Ioo hδ0 hδ4.le).symm
      have hd_disj : Disjoint (Set.Ioo (0 : ℝ) δ) (Set.Ico δ (1 / 4 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
      rw [hu, setIntegral_union hd_disj measurableSet_Ico
        (hprod_int.mono_set (Set.Ioo_subset_Ioo_right hδ4.le))
        (hprod_int.mono_set (Set.Ico_subset_Ioo_left hδ0))]
      have hp1 : |∫ t in Set.Ioo (0 : ℝ) δ, w t * f t| ≤ ε / 2 := by
        calc
          |∫ t in Set.Ioo (0 : ℝ) δ, w t * f t| ≤ ∫ t in Set.Ioo (0 : ℝ) δ, |w t * f t| := abs_integral_le_integral_abs
          _ ≤ ∫ t in Set.Ioo (0 : ℝ) δ, ε * w t := by
              apply setIntegral_mono_ae_restrict (hprod_int.mono_set (Set.Ioo_subset_Ioo_right hδ4.le)).abs
                ((hw_int.mono_set (Set.Ioo_subset_Ioo_right hδ4.le)).const_mul ε)
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, htδ⟩
              have hm : t ∈ Metric.ball (0 : ℝ) δ₁ := by
                rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
                linarith [lt_of_lt_of_le htδ (min_le_left _ _)]
              have hfε : |f t| < ε := by simpa [Real.dist_eq] using hball hm ht0
              rw [abs_mul, abs_of_pos (hw_pos t), mul_comm]
              exact mul_le_mul_of_nonneg_right hfε.le (hw_pos t).le
          _ ≤ ∫ t in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), ε * w t := by
              apply setIntegral_mono_set (hw_int.const_mul ε)
              · exact Eventually.of_forall fun t => mul_nonneg hε.le (hw_pos t).le
              · exact Eventually.of_forall (Set.Ioo_subset_Ioo_right hδ4.le)
          _ = ε * ((1 / Real.pi) * Real.arctan ((1 / 4 : ℝ) / y)) := by rw [integral_const_mul, hker_val y hy0]
          _ ≤ ε * (1 / 2) := by
              apply mul_le_mul_of_nonneg_left _ hε.le
              have h1 := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two ((1 / 4 : ℝ) / y)).le
                (by positivity [Real.pi_pos] : 0 ≤ 1 / Real.pi)
              have h2 : (1 / Real.pi) * (Real.pi / 2) = 1 / 2 := by field_simp [Real.pi_ne_zero]
              linarith
          _ = ε / 2 := by ring
      have hp2 : |∫ t in Set.Ico δ (1 / 4 : ℝ), w t * f t| < ε / 2 := by
        have hle : |∫ t in Set.Ico δ (1 / 4 : ℝ), w t * f t| ≤ (1 / 4 - δ) * ((y / (Real.pi * δ ^ 2)) * M) := by
          calc
            |∫ t in Set.Ico δ (1 / 4 : ℝ), w t * f t| ≤ ∫ t in Set.Ico δ (1 / 4 : ℝ), |w t * f t| := abs_integral_le_integral_abs
            _ ≤ ∫ _ in Set.Ico δ (1 / 4 : ℝ), (y / (Real.pi * δ ^ 2)) * M := by
                apply setIntegral_mono_ae_restrict (hprod_int.mono_set (Set.Ico_subset_Ioo_left hδ0)).abs
                  (integrableOn_const (by simp))
                filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
                rw [abs_mul, abs_of_pos (hw_pos t)]
                have hw_le : w t ≤ y / (Real.pi * δ ^ 2) := by
                  dsimp [w]; apply div_le_div_of_nonneg_left hy0.le (by positivity [Real.pi_pos])
                  have : δ ^ 2 ≤ t ^ 2 := by nlinarith [hδ0, ht.1]
                  nlinarith [Real.pi_pos, sq_nonneg y]
                exact mul_le_mul hw_le (hf_bdd t ⟨lt_of_lt_of_le hδ0 ht.1, ht.2⟩) (abs_nonneg _) (by positivity [Real.pi_pos])
            _ = (1 / 4 - δ) * ((y / (Real.pi * δ ^ 2)) * M) := by
                rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr hδ4.le), smul_eq_mul]
        have hlt : (1 / 4 - δ) * ((y / (Real.pi * δ ^ 2)) * M) < ε / 2 := by
          have h0 : (1 / 4 - δ) * M ≤ M + 1 := by nlinarith [hδ0, hM]
          have hfac : 0 ≤ y / (Real.pi * δ ^ 2) := by positivity [Real.pi_pos]
          have h1 : (1 / 4 - δ) * ((y / (Real.pi * δ ^ 2)) * M) ≤ (M + 1) * (y / (Real.pi * δ ^ 2)) := by
            have := mul_le_mul_of_nonneg_right h0 hfac; linarith
          have h2 : (M + 1) * (y / (Real.pi * δ ^ 2)) < ε / 2 := by
            have hd1 : 0 < Real.pi * δ ^ 2 := by positivity [Real.pi_pos]
            have hd2 : 0 < 2 * (M + 1) := by linarith
            dsimp [y₀] at hy_lt
            have hm := (lt_div_iff₀ hd2).mp hy_lt
            rw [mul_div_assoc', div_lt_iff₀ hd1]; linarith
          linarith
        linarith
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    -- Term 2: Left-side Poisson average tends to `0`!
    have hterm2 : Tendsto (fun y : ℝ => ∫ τ in Set.Ioo (0 : ℝ) (1 / 4 : ℝ),
        (y / (Real.pi * (τ ^ 2 + y ^ 2))) * (J0_holo_3d ((2 * (1 : ℝ) - τ : ℝ) : ℂ)).re)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hJ_lim0 : Tendsto (fun τ : ℝ => J0_3d (2 - τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hlog_top : Tendsto (fun τ : ℝ => Real.log (1 / τ) + 10) (𝓝[>] (0 : ℝ)) atTop := by
          have h1 : Tendsto (fun τ : ℝ => (1 : ℝ) / τ) (𝓝[>] (0 : ℝ)) atTop := by
            simpa [one_div] using tendsto_inv_nhdsGT_zero
          exact (Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds
        have hneg : Tendsto (fun τ : ℝ => -J0_3d (2 - τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hdiv := J0_3d_exact_asymp.div_atTop hlog_top
          refine hdiv.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with τ ⟨hτ0, hτ4⟩
          have hLp : Real.log (1 / τ) + 10 ≠ 0 := by
            have : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
            linarith
          field_simp [hLp]
        simpa using hneg.neg
      have hJ_cont : ContinuousOn (fun τ : ℝ => J0_3d (2 - τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) := by
        intro τ₀ ⟨hτ₀0, hτ₀4⟩
        have hct : ContinuousAt (fun τ : ℝ => -c0_3d + ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / (ε + τ)) τ₀ := by
          apply ContinuousAt.add continuousAt_const
          refine tendsto_integral_filter_of_dominated_convergence (fun ε => rho3d ε / ε) ?_ ?_
            rho3d_div_eps_integrable ?_
          · filter_upwards [Ioo_mem_nhds hτ₀0 hτ₀4] with τ ⟨hτ0, _⟩
            have hc : ContinuousOn (fun ε : ℝ => rho3d ε / (ε + τ)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
              (continuousOn_rho3d (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1)).div (by fun_prop)
                (fun _ hε => ne_of_gt (by linarith [hε.1]))
            exact hc.aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [Ioo_mem_nhds hτ₀0 hτ₀4] with τ ⟨hτ0, _⟩
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
            have hnn := (rho3d_bounds hε.1 hε.2.le).1
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by linarith [hε.1]))]
            exact div_le_div_of_nonneg_left hnn hε.1 (by linarith)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
            exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
              (by show ε + τ₀ ≠ 0; linarith [hε.1])).tendsto
        have hcongr : (fun τ : ℝ => J0_3d (2 - τ)) =ᶠ[𝓝 τ₀]
            (fun τ : ℝ => -c0_3d + ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / (ε + τ)) := by
          filter_upwards [Ioo_mem_nhds hτ₀0 hτ₀4] with τ ⟨hτ0, _⟩
          rw [J0_3d_real_eq (by linarith)]
          congr 1; apply integral_congr_ae; refine Eventually.of_forall fun ε => by ring_nf
        exact (hct.congr hcongr.symm).continuousWithinAt
      have hJ_bdd : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 4 : ℝ), |J0_3d (2 - τ)| ≤ 32 * Real.pi * 2001 := by
        intro τ ⟨hτ0, hτ4⟩
        have hpos : 0 ≤ -J0_3d (2 - τ) := by
          rw [J0_3d_neg_eq hτ0]
          exact setIntegral_nonneg measurableSet_Ioo fun ε hε => by positivity [(rho3d_bounds hε.1 hε.2.le).1, hε.1]
        have hub := J0_3d_upper_ibp hτ0 hτ4
        have hL : 1 ≤ Real.log (1 / τ) + 10 := by
          have : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
          linarith
        have h1 : 32 * Real.pi / (Real.log (1 / τ) + 10) ≤ 32 * Real.pi := div_le_self (by positivity [Real.pi_pos]) hL
        have h2 : 32 * Real.pi * 2000 / (Real.log (1 / τ) + 10) ^ 2 ≤ 32 * Real.pi * 2000 :=
          div_le_self (by positivity [Real.pi_pos]) (by nlinarith)
        rw [← abs_neg, abs_of_nonneg hpos]; linarith
      simpa [J0_3d] using hPois_zero (fun τ => J0_3d (2 - τ)) (32 * Real.pi * 2001) (by positivity [Real.pi_pos])
        (hJ_cont.aestronglyMeasurable measurableSet_Ioo) hJ_bdd hJ_lim0
    -- Term 3: Right-side Poisson average tends to `0` since `(J0_bv_3d (2 + ε)).re → 0`!
    have hterm3 : Tendsto (fun y : ℝ => ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ),
        (y / (Real.pi * (ε ^ 2 + y ^ 2))) * (J0_bv_3d (2 * (1 : ℝ) + ε)).re)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hbv_cont : ContinuousOn (fun ε : ℝ => (J0_bv_3d (2 + ε)).re) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) := by
        have hc : ContinuousOn (fun ε : ℝ => -(32 * Real.pi) * (Real.log (1 / ε) + 10) /
            ((Real.log (1 / ε) + 10) ^ 2 + Real.pi ^ 2)) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) := by
          have hlog : ContinuousOn (fun ε : ℝ => Real.log (1 / ε) + 10) (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
            continuousOn_log_inv_add10 (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1)
          exact (continuousOn_const.mul hlog).div ((hlog.pow 2).add continuousOn_const)
            (fun _ _ => by positivity [Real.pi_pos])
        exact hc.congr fun ε hε => (J0_bv_3d_props hε.1).2.1
      have hbv_bdd : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4 : ℝ), |(J0_bv_3d (2 + ε)).re| ≤ 32 * Real.pi := by
        intro ε ⟨hε0, hε4⟩
        rw [(J0_bv_3d_props hε0).2.1]
        have hL : 1 ≤ Real.log (1 / ε) + 10 := by
          have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
          linarith
        rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity [Real.pi_pos]),
            abs_of_pos (by linarith : 0 < Real.log (1 / ε) + 10),
            abs_of_pos (by positivity [Real.pi_pos] : 0 < (Real.log (1 / ε) + 10) ^ 2 + Real.pi ^ 2),
            div_le_iff₀ (by positivity [Real.pi_pos])]
        have hsq_ge : Real.log (1 / ε) + 10 ≤ (Real.log (1 / ε) + 10) ^ 2 + Real.pi ^ 2 := by
          nlinarith [hL, sq_nonneg Real.pi]
        nlinarith [Real.pi_pos, hsq_ge]
      have hbv_lim : Tendsto (fun ε : ℝ => (J0_bv_3d (2 + ε)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hlog_top : Tendsto (fun ε : ℝ => Real.log (1 / ε) + 10) (𝓝[>] (0 : ℝ)) atTop := by
          have h1 : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) (𝓝[>] (0 : ℝ)) atTop := by
            simpa [one_div] using tendsto_inv_nhdsGT_zero
          exact (Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds
        have h0 : Tendsto (fun ε : ℝ => -(32 * Real.pi) / (Real.log (1 / ε) + 10)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_const_nhds.div_atTop hlog_top
        have h1 : Tendsto (fun ε : ℝ => (1 : ℝ) / (1 + Real.pi ^ 2 / (Real.log (1 / ε) + 10) ^ 2))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hd : Tendsto (fun ε : ℝ => 1 + Real.pi ^ 2 / (Real.log (1 / ε) + 10) ^ 2)
              (𝓝[>] (0 : ℝ)) (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := Real.pi ^ 2)).div_atTop
                ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_top))
          have h := (tendsto_const_nhds (x := (1 : ℝ))).div hd one_ne_zero
          rwa [div_one] at h
        have hprod := h0.mul h1
        rw [zero_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
        rw [(J0_bv_3d_props hε0).2.1]
        have hLp : 0 < Real.log (1 / ε) + 10 := by
          have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
          linarith
        have hD : (Real.log (1 / ε) + 10) ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
        field_simp [hLp.ne', hD]
      simpa using hPois_zero (fun ε => (J0_bv_3d (2 + ε)).re) (32 * Real.pi) (by positivity [Real.pi_pos])
        (hbv_cont.aestronglyMeasurable measurableSet_Ioo) hbv_bdd hbv_lim
    simpa using hterm1.sub (hterm2.add hterm3)
  hLusinPrivalov := fun r₁ _ _ _ => by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    simpa using (J0_bv_3d_props hε.1).2.2.2.1
  hHerglotz := fun r₁ hr₁ hr₁_le _ _ => by
    refine ⟨500, by norm_num, fun τ hτ0 hτr1 => ?_⟩
    have hτ4 : τ < 1 / 4 := by linarith
    have hpt : ∀ ε ∈ Set.Ioo (0 : ℝ) (r₁ / 2),
        ((J0_bv_3d (2 * (1 : ℝ) + ε)).im / ‖J0_bv_3d (2 * (1 : ℝ) + ε)‖ ^ 2) / (ε + τ) =
          (1 / 32 : ℝ) / (ε + τ) := by
      intro ε hε
      have hp := J0_bv_3d_props hε.1
      have him_pos : 0 < (J0_bv_3d (2 + ε)).im := by
        have h1 := hp.1
        have h2 : 0 < rho3d ε := by unfold rho3d; positivity [Real.pi_pos]
        have h3 : (J0_bv_3d (2 + ε)).im = Real.pi * rho3d ε := by
          rw [← h1]; field_simp [Real.pi_ne_zero]
        rw [h3]; positivity [Real.pi_pos]
      simp only [mul_one]
      rw [hp.2.2.1]; field_simp [him_pos.ne']
    have hint_rhs : IntegrableOn (fun ε : ℝ => (1 / 32 : ℝ) / (ε + τ)) (Set.Ioo (0 : ℝ) (r₁ / 2)) volume := by
      have hc : ContinuousOn (fun ε : ℝ => (1 / 32 : ℝ) / (ε + τ)) (Set.Icc 0 (r₁ / 2)) :=
        continuousOn_const.div (by fun_prop) (fun ε hε => by linarith [hε.1])
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    refine ⟨hint_rhs.congr_fun (fun ε hε => (hpt ε hε).symm) measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hpt]
    -- Evaluate `(1/π) ∫_0^{r₁/2} (1/32)/(ε + τ) dε = (1/(32π)) log((r₁/2 + τ)/τ)`:
    have heval : (∫ ε in Set.Ioo (0 : ℝ) (r₁ / 2), (1 / 32 : ℝ) / (ε + τ)) =
        (1 / 32 : ℝ) * Real.log ((r₁ / 2 + τ) / τ) := by
      have hderiv : ∀ ε ∈ Set.uIcc (0 : ℝ) (r₁ / 2),
          HasDerivAt (fun x : ℝ => (1 / 32 : ℝ) * Real.log (x + τ)) ((1 / 32 : ℝ) / (ε + τ)) ε := by
        intro ε hε; rw [Set.uIcc_of_le (by linarith)] at hε
        have hd := (((hasDerivAt_id' ε).add_const τ).log (by linarith [hε.1])).const_mul (1 / 32 : ℝ)
        convert hd using 1; ring
      have hiv : IntervalIntegrable (fun ε : ℝ => (1 / 32 : ℝ) / (ε + τ)) volume 0 (r₁ / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]; exact hint_rhs
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hiv
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      rw [hftc, zero_add, ← mul_sub, ← Real.log_div (by linarith) hτ0.ne']
    rw [heval]
    have hlog_ub : Real.log ((r₁ / 2 + τ) / τ) ≤ Real.log (1 / τ) := by
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hτ0.le
    -- Use `J0_3d_upper_ibp`!
    set L : ℝ := Real.log (1 / τ) + 10
    have hlog_nn : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
    have hL : 10 ≤ L := by dsimp [L]; linarith
    have hub := J0_3d_upper_ibp hτ0 hτ4
    have hJpos : 0 < -J0_3d (2 - τ) := by
      have hs := J0_3d_strict_lower hτ0 hτ4
      have hpos : 0 < 2 * (1 : ℝ) ^ 4 / (2 * (1 ^ 2 / (16 * Real.pi ^ 2)) * yukawaBubble3D 1 (2 - τ) + 10 + 0) :=
        div_pos (by norm_num) hs.1
      linarith [hs.2]
    have hinv_ge : (32 * Real.pi / L + 32 * Real.pi * 2000 / L ^ 2)⁻¹ ≤ 1 / (-J0_3d (2 - τ)) := by
      rw [one_div]; exact inv_anti₀ hJpos hub
    have hbound : (1 / Real.pi) * ((1 / 32 : ℝ) * Real.log (1 / τ)) - 500 ≤
        (32 * Real.pi / L + 32 * Real.pi * 2000 / L ^ 2)⁻¹ := by
      have hden_pos : 0 < 32 * Real.pi / L + 32 * Real.pi * 2000 / L ^ 2 := by positivity [Real.pi_pos]
      rw [← one_div, le_div_iff₀ hden_pos]
      have h1 : ((1 / Real.pi) * ((1 / 32 : ℝ) * Real.log (1 / τ)) - 500) ≤
          (1 / Real.pi) * ((1 / 32 : ℝ) * L) - 500 := by
        dsimp [L]; have : 0 ≤ (1 / Real.pi) * (1 / 32 : ℝ) := by positivity [Real.pi_pos]
        nlinarith
      have hprod_le : ((1 / Real.pi) * ((1 / 32 : ℝ) * L) - 500) *
          (32 * Real.pi / L + 32 * Real.pi * 2000 / L ^ 2) ≤ 1 := by
        have hrew : ((1 / Real.pi) * ((1 / 32 : ℝ) * L) - 500) *
            (32 * Real.pi / L + 32 * Real.pi * 2000 / L ^ 2) =
            1 + (2000 - 16000 * Real.pi) / L - (32000000 * Real.pi) / L ^ 2 := by
          field_simp [Real.pi_ne_zero, (by linarith : L ≠ 0)]; ring
        rw [hrew]
        have ha : (2000 - 16000 * Real.pi) / L ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) (by linarith)
        have hb : 0 ≤ (32000000 * Real.pi) / L ^ 2 := by positivity [Real.pi_pos]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 hden_pos.le) hprod_le
    have hlog_step : (1 / Real.pi) * ((1 / 32 : ℝ) * Real.log ((r₁ / 2 + τ) / τ)) ≤
        (1 / Real.pi) * ((1 / 32 : ℝ) * Real.log (1 / τ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ub (by norm_num)) (by positivity [Real.pi_pos])
    rw [mul_one]
    change _ ≤ 1 / (-J0_3d (2 - τ))
    linarith

/-- Constant source vector `w0_3d ∈ L²(0, 1/4)` for `witnessSharpLimitInputs2`. -/
noncomputable def w0_3d : L2Ioo (1 / 4) :=
  mkL2Ioo (M := 32 * Real.pi) (by norm_num)
    (ρ := rho3d)
    (continuousOn_rho3d (Set.Ioo (0 : ℝ) (1 / 4 : ℝ)) (fun _ hε => hε.1))
    (fun t ⟨ht0, ht4⟩ => ⟨(rho3d_bounds ht0 ht4.le).1, (rho3d_bounds ht0 ht4.le).2.1⟩)

/-- Witness for `SharpLimitInputs 2 ℂ (L2Ioo (1 / 4))` sharing `J0_3d` with `witnessSlow3DInputs`! -/
noncomputable def witnessSharpLimitInputs2 : SharpLimitInputs 2 ℂ (L2Ioo (1 / 4)) where
  hd_sp := Or.inr rfl
  m := 1
  hm := zero_lt_one
  Z := 1
  hZ := zero_lt_one
  t0 := 2
  ht0 := by norm_num
  r_s := 1 / 4
  hr_s := by norm_num
  hr_s_lt := by norm_num
  R := mulResolventFamily (1 / 4)
  hR_id := fun _ _ _ hz1 _ hz2 => mulResolventFamily_id (by linarith) (by linarith)
  hR_symm := fun _ _ hz x y => mulResolventFamily_symm (by linarith) x y
  hR_pos := fun _ _ hz x => mulResolventFamily_pos (by linarith) x
  hR_norm := fun _ _ hz x => by simpa using mulResolventFamily_norm (by linarith) x
  wBar := fun _ => w0_3d
  wBar' := fun _ => 0
  h_an := fun _ => -c0_3d
  h_an' := fun _ => 0
  C_w := 0
  hC_w := le_rfl
  hwBar_deriv := fun ζ _ _ => ⟨hasDerivAt_const ζ w0_3d, by simp⟩
  hh_an_deriv := fun z _ _ => ⟨hasDerivAt_const z (-c0_3d), by simp⟩
  J0 := J0_3d
  hJ0_eq_res := fun z _ hz2 => by
    rw [J0_3d_real_eq (by linarith)]
    unfold w0_3d
    rw [inner_mulResolvent_mkL2Ioo (by norm_num) (by linarith)]
  vFar := fun z _ => (Real.exp (-4) / 4) * |J0_3d z| * Real.sqrt (greenNormSq 2 (relKappa 1 z))
  gFar := fun z _ => Real.sqrt (greenNormSq 2 (relKappa 1 z))
  gNear := fun _ _ => 0
  hvFar_nonneg := fun _ _ => by positivity
  hgFar_nonneg := fun _ _ => Real.sqrt_nonneg _
  hgNear_nonneg := fun _ _ => le_rfl
  hg_pythag := fun z _ hz1 hz2 _ => by
    have hκ : 0 < relKappa 1 z := Real.sqrt_pos.mpr (by nlinarith)
    have hgn : 0 ≤ greenNormSq 2 (relKappa 1 z) := by
      unfold greenNormSq; simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]; positivity [Real.pi_pos]
    simp [Real.sq_sqrt hgn]
  C_gNear := 0
  hC_gNear := le_rfl
  hgNear_bound := fun _ _ _ _ _ => by simp
  C_far := 0
  hC_far := le_rfl
  C_far1 := 0
  hC_far1 := le_rfl
  hfar_est := fun z _ _ _ _ => by
    have hval : Real.exp (-2 * 2 * 1) / (4 * 1) = Real.exp (-4) / 4 := by norm_num
    rw [hval, sub_self, abs_zero]; simp
  looseOfBlowup := fun _ =>
    witnessLooseFamilyData ((1 ^ 2 / (4 * (1 : ℝ) ^ 2)) * Real.exp (-4 * 2 * 1)) (by positivity)
  hloose_N0 := fun _ => rfl
  hloose_norm := fun _ => by simp [witnessLooseFamilyData]
  hloose_fiber := fun _ _ _ => by
    have hτ_map : Tendsto (fun z : ℝ => 2 - z) (𝓝[<] (2 * (1 : ℝ))) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun z : ℝ => 2 - z) (𝓝[<] (2 * (1 : ℝ))) (𝓝 (2 - 2)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left (by simpa using nhdsWithin_le_nhds (s := Set.Iio (2 * (1 : ℝ)))))
        simpa using h1
      · filter_upwards [self_mem_nhdsWithin] with z hz
        show 0 < 2 - z; linarith [show z < 2 * 1 from hz]
    have hJ_lim := J0_3d_exact_asymp.comp hτ_map
    have hu_lim := norm_sq_3d_asymp.comp hτ_map
    have hκ2_rat : Tendsto (fun z : ℝ => (relKappa 1 z) ^ 2 / (2 - z)) (𝓝[<] (2 * (1 : ℝ))) (𝓝 1) := by
      have hc : Continuous (fun z : ℝ => (2 + z) / 4) := by fun_prop
      have hv : (2 + (2 : ℝ)) / 4 = 1 := by norm_num
      have h0 : Tendsto (fun z : ℝ => (2 + z) / 4) (𝓝[<] (2 * (1 : ℝ))) (𝓝 1) := by
        simpa [hv] using (hc.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Iio (2 * (1 : ℝ))))
      refine h0.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 * 1 by norm_num)] with z ⟨hz1, hz2⟩
      unfold relKappa; rw [Real.sq_sqrt (by nlinarith)]; field_simp [(by linarith : 2 - z ≠ 0)]; ring
    have hprod : Tendsto
        (fun z : ℝ => (1 : ℝ) -
          ((Real.log (1 / (2 - z)) + 10) * (-J0_3d (2 - (2 - z)))) ^ 2 /
            (32 * Real.pi * ((relKappa 1 z) ^ 2 / (2 - z)) *
              ((2 - z) * (Real.log (1 / (2 - z)) + 10) ^ 2 *
                ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / (ε + (2 - z)) ^ 2)))
        (𝓝[<] (2 * (1 : ℝ))) (𝓝 0) := by
      have hnum := hJ_lim.pow 2
      have hden := (hκ2_rat.const_mul (32 * Real.pi)).mul hu_lim
      have hdiv := hnum.div hden (by positivity [Real.pi_pos])
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have hv : (1 : ℝ) - (32 * Real.pi) ^ 2 / (32 * Real.pi * 1 * (32 * Real.pi)) = 0 := by
        field_simp [Real.pi_ne_zero]; ring
      rwa [hv] at h1
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (7 / 4 : ℝ) < 2 * 1 by norm_num)] with z ⟨hz1, hz2⟩
    have hz2' : z < 2 := by linarith
    have hτp : 0 < 2 - z := by linarith
    have hLp : 0 < Real.log (1 / (2 - z)) + 10 := by
      have : 0 ≤ Real.log (1 / (2 - z)) := Real.log_nonneg ((one_le_div hτp).mpr (by linarith))
      linarith
    have hκp : 0 < relKappa 1 z := Real.sqrt_pos.mpr (by nlinarith)
    have hgn : greenNormSq 2 (relKappa 1 z) = 1 / (4 * Real.pi * (relKappa 1 z) ^ 2) := by
      unfold greenNormSq; simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
    have hgn_nn : 0 ≤ 1 / (4 * Real.pi * (relKappa 1 z) ^ 2) := by positivity [Real.pi_pos]
    have hexp : Real.exp (-4 * 2 * 1) = (Real.exp (-4)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos _
    have hnorm_eq : ‖mulResolventFamily (1 / 4) z w0_3d‖ ^ 2 =
        ∫ ε in Set.Ioo (0 : ℝ) (1 / 4 : ℝ), rho3d ε / (ε + (2 - z)) ^ 2 := by
      unfold w0_3d
      rw [norm_sq_mulResolvent_mkL2Ioo (by norm_num) hz2']
      apply integral_congr_ae; refine Eventually.of_forall fun ε => by ring_nf
    dsimp [witnessLooseFamilyData]
    have hinner : ((1 : ℂ) * (starRingEnd ℂ) 1).re = 1 := by simp
    have h2z : 2 - (2 - z) = z := by ring
    simp only [hinner, hgn, one_pow, div_pow, mul_pow, Real.sq_sqrt hgn_nn, sq_abs, hexp, hnorm_eq, h2z]
    field_simp [hκp.ne', hτp.ne', hLp.ne', hexp_pos.ne', Real.pi_ne_zero]
    ring

/-- Concrete witness for the full coupled 3D system `HardDisk3DSystem ℂ (L2Ioo (1 / 4))` of Theorem 1.2! -/
noncomputable def witnessHardDisk3DSystem : HardDisk3DSystem ℂ (L2Ioo (1 / 4)) where
  slow := witnessSlow3DInputs
  sharp := witnessSharpLimitInputs2
  hm_eq := rfl
  hZ_eq := rfl
  hJ0_eq := rfl

/-! ### Part 5: Non-Vacuity Theorems for ALL 14 Input Structures -/

/-- Concrete non-vacuity theorems inhabiting ALL 14 input structures in `Core.lean`! -/
theorem nonvacuity_decay (d_sp : ℕ) : Nonempty (DecayInputs d_sp ℂ) := ⟨witnessDecayInputs d_sp⟩
theorem nonvacuity_markov : Nonempty (MarkovSlabData ℂ) := ⟨witnessMarkovSlabData⟩
theorem nonvacuity_source : Nonempty (SourceLimitInputs ℂ ℂ) := ⟨witnessSourceLimitInputs⟩
theorem nonvacuity_strict : Nonempty StrictSignInputs := ⟨witnessStrictSignInputs⟩
theorem nonvacuity_scatter3d : Nonempty (Scattering3DInputs ℂ) := ⟨witnessScattering3DInputs⟩
theorem nonvacuity_twodim : Nonempty TwoDimInputs := ⟨witnessTwoDimInputs⟩
theorem nonvacuity_slow3d : Nonempty Slow3DInputs := ⟨witnessSlow3DInputs⟩
theorem nonvacuity_pair : Nonempty (PairCumulantData 2) := ⟨witnessPairCumulantData⟩
theorem nonvacuity_back : Nonempty BackTowerData := ⟨witnessBackTowerData⟩
theorem nonvacuity_loose : Nonempty (LooseFamilyData ℂ) := ⟨witnessLooseFamilyData 1 zero_lt_one⟩
theorem nonvacuity_resolvent_source : Nonempty (ResolventSourceInputs (L2Ioo 1)) :=
  ⟨witnessSharpLimitInputs1.toResolventSource⟩
theorem nonvacuity_sharp1 : Nonempty (SharpLimitInputs 1 ℂ (L2Ioo 1)) := ⟨witnessSharpLimitInputs1⟩
theorem nonvacuity_sharp2 : Nonempty (SharpLimitInputs 2 ℂ (L2Ioo (1 / 4))) := ⟨witnessSharpLimitInputs2⟩
theorem nonvacuity_twodim_full : Nonempty (TwoDimFullSystem ℂ (L2Ioo 1)) := ⟨witnessTwoDimFullSystem⟩
theorem nonvacuity_harddisk3d : Nonempty (HardDisk3DSystem ℂ (L2Ioo (1 / 4))) := ⟨witnessHardDisk3DSystem⟩

end HardDiskScattering.Proofs
