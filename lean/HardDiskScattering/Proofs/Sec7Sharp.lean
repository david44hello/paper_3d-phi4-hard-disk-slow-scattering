-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
public import HardDiskScattering.Proofs.Integrals
public import HardDiskScattering.Proofs.Sec2Decay
public import HardDiskScattering.Proofs.Sec5TwoDim
public import HardDiskScattering.Proofs.Sec6Slow3D
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace HardDiskScattering.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 7: Slow Particles Are Impenetrable
(Lemmas 7.2, 7.3, 7.4, Proposition 7.5, Lemma 7.6, ODE integration, Theorem 7.1, Corollary 7.7) -/

/-- Lemma 7.3 (`shp12:pairs`, geometric-mean cumulant decay):
From the three-pairing upper bounds on `|U_ψ|`, taking the geometric mean proves
`|U_ψ(x)| ≤ C_pair exp(-(m / 3) * diam4 x)`. -/
theorem lem_7_3_pair_cumulant_decay {d_sp : ℕ} (P : PairCumulantData d_sp)
    (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) :
    |P.U_psi x| ≤ P.C_pair * Real.exp (-(P.m / 3) * diam4 x) := by
  have h1 := P.hpair01_23 x
  have h2 := P.hpair02_13 x
  have h3 := P.hpair03_12 x
  have hsum_ge :
      diam4 x ≤ (‖x 0 - x 1‖ + ‖x 2 - x 3‖) + (‖x 0 - x 2‖ + ‖x 1 - x 3‖) +
        (‖x 0 - x 3‖ + ‖x 1 - x 2‖) := by
    have hnn01 : 0 ≤ ‖x 0 - x 1‖ := norm_nonneg _
    have hnn02 : 0 ≤ ‖x 0 - x 2‖ := norm_nonneg _
    have hnn03 : 0 ≤ ‖x 0 - x 3‖ := norm_nonneg _
    have hnn12 : 0 ≤ ‖x 1 - x 2‖ := norm_nonneg _
    have hnn13 : 0 ≤ ‖x 1 - x 3‖ := norm_nonneg _
    have hnn23 : 0 ≤ ‖x 2 - x 3‖ := norm_nonneg _
    unfold diam4
    apply max_le
    · apply max_le
      · apply max_le <;> linarith
      · apply max_le <;> linarith
    · apply max_le <;> linarith
  have hcube :
      |P.U_psi x| ^ 3 ≤ (P.C_pair * Real.exp (-(P.m / 3) * diam4 x)) ^ 3 := by
    have hmul12 : |P.U_psi x| * |P.U_psi x| ≤
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 1‖ + ‖x 2 - x 3‖))) *
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 2‖ + ‖x 1 - x 3‖))) :=
      mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg P.hC_pair (Real.exp_nonneg _))
    have hmul123 : |P.U_psi x| ^ 3 ≤
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 1‖ + ‖x 2 - x 3‖))) *
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 2‖ + ‖x 1 - x 3‖))) *
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 3‖ + ‖x 1 - x 2‖))) := by
      have hpow : |P.U_psi x| ^ 3 = |P.U_psi x| * |P.U_psi x| * |P.U_psi x| := by ring
      rw [hpow]
      exact mul_le_mul hmul12 h3 (abs_nonneg _) (by positivity [P.hC_pair])
    have hexp_comb :
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 1‖ + ‖x 2 - x 3‖))) *
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 2‖ + ‖x 1 - x 3‖))) *
        (P.C_pair * Real.exp (-P.m * (‖x 0 - x 3‖ + ‖x 1 - x 2‖))) =
        P.C_pair ^ 3 * Real.exp (-P.m * ((‖x 0 - x 1‖ + ‖x 2 - x 3‖) +
          (‖x 0 - x 2‖ + ‖x 1 - x 3‖) + (‖x 0 - x 3‖ + ‖x 1 - x 2‖))) := by
      have ha :
          Real.exp (-P.m * (‖x 0 - x 1‖ + ‖x 2 - x 3‖)) *
          Real.exp (-P.m * (‖x 0 - x 2‖ + ‖x 1 - x 3‖)) *
          Real.exp (-P.m * (‖x 0 - x 3‖ + ‖x 1 - x 2‖)) =
          Real.exp (-P.m * ((‖x 0 - x 1‖ + ‖x 2 - x 3‖) +
            (‖x 0 - x 2‖ + ‖x 1 - x 3‖) + (‖x 0 - x 3‖ + ‖x 1 - x 2‖))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc
        _ = P.C_pair ^ 3 * (Real.exp (-P.m * (‖x 0 - x 1‖ + ‖x 2 - x 3‖)) *
            Real.exp (-P.m * (‖x 0 - x 2‖ + ‖x 1 - x 3‖)) *
            Real.exp (-P.m * (‖x 0 - x 3‖ + ‖x 1 - x 2‖))) := by ring
        _ = _ := by rw [ha]
    have hrhs_cube :
        (P.C_pair * Real.exp (-(P.m / 3) * diam4 x)) ^ 3 =
          P.C_pair ^ 3 * Real.exp (-P.m * diam4 x) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    rw [hrhs_cube]
    refine le_trans hmul123 ?_
    rw [hexp_comb]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg P.hC_pair 3)
    apply Real.exp_le_exp.mpr
    nlinarith [P.hm]
  -- Extract cube root by monotonicity of `t ↦ t^3` on `[0, ∞)`.
  by_contra hgt
  have hlt : P.C_pair * Real.exp (-(P.m / 3) * diam4 x) < |P.U_psi x| := lt_of_not_ge hgt
  have hpow_lt : (P.C_pair * Real.exp (-(P.m / 3) * diam4 x)) ^ 3 < |P.U_psi x| ^ 3 :=
    pow_lt_pow_left₀ hlt (mul_nonneg P.hC_pair (Real.exp_nonneg _)) (by decide : 3 ≠ 0)
  linarith

/-- Lemma 7.6 (`shp12:back`, backward splitting-tower error summation):
For a super-geometric tower of scales `L_* = ρ_0, ρ_{k+1} ≥ 2 ρ_k` with step error
`stepErr k ≤ C_err * (ρ_k)^{-1/3}`, the total accumulated error over any finite tower is
`O(L_*^{-1/3})` uniformly in the tower height `N`. -/
theorem lem_7_6_back_tower (B : BackTowerData) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.range N, B.stepErr k) ≤
        (B.C_err / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))) * B.L_star ^ (-(1 / 3 : ℝ)) := by
  have hL_pos : 0 < B.L_star := lt_of_lt_of_le zero_lt_one B.hL_star
  have hscale_ge : ∀ k : ℕ, (2 : ℝ) ^ k * B.L_star ≤ B.scales k := by
    intro k
    induction k with
    | zero => simp [B.hscales_base]
    | succ k ih =>
      calc
        (2 : ℝ) ^ (k + 1) * B.L_star = 2 * ((2 : ℝ) ^ k * B.L_star) := by ring
        _ ≤ 2 * B.scales k := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ B.scales (k + 1) := B.hscales_grow k
  set q : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := by
    dsimp [q]
    have h1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    simpa using h1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hterm : ∀ k : ℕ, B.stepErr k ≤ (B.C_err * B.L_star ^ (-(1 / 3 : ℝ))) * q ^ k := by
    intro k
    have hsk_pos : 0 < (2 : ℝ) ^ k * B.L_star := by positivity
    have hpow_le : (B.scales k) ^ (-(1 / 3 : ℝ)) ≤ ((2 : ℝ) ^ k * B.L_star) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hsk_pos (hscale_ge k) (by norm_num)
    have hsplit : ((2 : ℝ) ^ k * B.L_star) ^ (-(1 / 3 : ℝ)) =
        q ^ k * B.L_star ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hL_pos.le]
      congr 1
      dsimp [q]
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc
      B.stepErr k ≤ B.C_err * (B.scales k) ^ (-(1 / 3 : ℝ)) := B.hstepErr_le k
      _ ≤ B.C_err * (((2 : ℝ) ^ k * B.L_star) ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_le B.hC_err
      _ = (B.C_err * B.L_star ^ (-(1 / 3 : ℝ))) * q ^ k := by rw [hsplit]; ring
  intro N
  have hsum : (∑ k ∈ Finset.range N, B.stepErr k) ≤
      (B.C_err * B.L_star ^ (-(1 / 3 : ℝ))) * ∑ k ∈ Finset.range N, q ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hterm k
  have hgeom : (∑ k ∈ Finset.range N, q ^ k) ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt1.ne]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    apply div_le_div_of_nonneg_right _ h1mq.le
    linarith [pow_nonneg hq_pos.le N]
  calc
    (∑ k ∈ Finset.range N, B.stepErr k)
        ≤ (B.C_err * B.L_star ^ (-(1 / 3 : ℝ))) * (1 / (1 - q)) :=
          le_trans hsum (mul_le_mul_of_nonneg_left hgeom (by positivity [B.hC_err]))
    _ = (B.C_err / (1 - q)) * B.L_star ^ (-(1 / 3 : ℝ)) := by ring

/-- Proposition 7.5 (`shp12:loose`):
For every loose family `D : LooseFamilyData H`, there exists `ε(ρ) ≥ 0` with `ε(ρ) → 0` as
`ρ → ∞` such that for every `ρ ≥ 1` and `δ > 0`, eventually as `L → ∞`,
`‖w_L - V u_L‖² ≤ ε(ρ) + δ`. -/
theorem prop_7_5_loose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : LooseFamilyData H) :
    ∃ ε_fun : ℝ → ℝ,
      (∀ ρ : ℝ, 0 ≤ ε_fun ρ) ∧
      Tendsto ε_fun atTop (𝓝 0) ∧
      (∀ ρ : ℝ, 1 ≤ ρ → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ (L : ℝ) in atTop, ‖D.w L - D.Vu ρ L‖ ^ 2 ≤ ε_fun ρ + δ) := by
  let ε_fun : ℝ → ℝ := fun ρ =>
    max 0
      (D.C_split ^ 2 * (max 1 ρ / D.c2) ^ (-(1 / 2 : ℝ)) +
       D.C_split * (max 1 ρ / D.c2)⁻¹ +
       D.C_split ^ 2 * ((max 1 ρ / D.c2) ^ (-(1 / 3 : ℝ)) + Real.exp (-D.c1 * Real.sqrt (max 1 ρ))) +
       D.C_split * Real.exp (-D.c1 * Real.sqrt (max 1 ρ)))
  have hε_nn : ∀ ρ : ℝ, 0 ≤ ε_fun ρ := fun _ => le_max_left _ _
  have hε_lim : Tendsto ε_fun atTop (𝓝 0) := by
    have hmax : Tendsto (fun ρ : ℝ => max 1 ρ) atTop atTop :=
      tendsto_atTop_mono (fun ρ => le_max_right 1 ρ) tendsto_id
    have hdiv : Tendsto (fun ρ : ℝ => max 1 ρ / D.c2) atTop atTop :=
      Tendsto.atTop_div_const D.hc2 hmax
    have hp12 : Tendsto (fun ρ : ℝ => (max 1 ρ / D.c2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hdiv
    have hp13 : Tendsto (fun ρ : ℝ => (max 1 ρ / D.c2) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hdiv
    have hinv : Tendsto (fun ρ : ℝ => (max 1 ρ / D.c2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdiv
    have hexp : Tendsto (fun ρ : ℝ => Real.exp (-D.c1 * Real.sqrt (max 1 ρ))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun ρ : ℝ => Real.sqrt (max 1 ρ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hmax
      have hneg : Tendsto (fun ρ : ℝ => -D.c1 * Real.sqrt (max 1 ρ)) atTop atBot := by
        have := tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop D.hc1 hsq)
        simpa [Function.comp_def, neg_mul] using this
      exact Real.tendsto_exp_atBot.comp hneg
    have hsum : Tendsto (fun ρ : ℝ =>
        D.C_split ^ 2 * (max 1 ρ / D.c2) ^ (-(1 / 2 : ℝ)) +
        D.C_split * (max 1 ρ / D.c2)⁻¹ +
        D.C_split ^ 2 * ((max 1 ρ / D.c2) ^ (-(1 / 3 : ℝ)) + Real.exp (-D.c1 * Real.sqrt (max 1 ρ))) +
        D.C_split * Real.exp (-D.c1 * Real.sqrt (max 1 ρ))) atTop (𝓝 0) := by
      have t1 := hp12.const_mul (D.C_split ^ 2)
      have t2 := hinv.const_mul D.C_split
      have t3 := (hp13.add hexp).const_mul (D.C_split ^ 2)
      have t4 := hexp.const_mul D.C_split
      simpa using ((t1.add t2).add t3).add t4
    simpa [ε_fun, max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hsum
  refine ⟨ε_fun, hε_nn, hε_lim, ?_⟩
  intro ρ hρ δ hδ
  have hδ1 : 0 < δ / 3 := by linarith
  have hδ2 : 0 < δ / (3 * (D.C_split + 1)) := by positivity [D.hC_split]
  filter_upwards [D.hsplit_approx ρ hρ, D.hW1_bound ρ hρ (δ / 3) hδ1,
    D.hW2_back ρ hρ (δ / (3 * (D.C_split + 1))) hδ2,
    D.hV2f_perp ρ hρ (δ / 3) hδ1, D.hw_rem_bdd ρ hρ]
    with L hsp hW1 hW2 hV2f hw_bdd
  rw [← D.hw_rem_def ρ L]
  -- Decompose `‖w'‖² = Re ⟨w', w'⟩ = Re ⟨w' - (W1 + W2), w'⟩ + Re ⟨W1, w'⟩ + Re ⟨W2 - V2f, w'⟩ + Re ⟨V2f, w'⟩`!
  have hdecomp : ‖D.w_rem ρ L‖ ^ 2 =
      (inner ℂ (D.w_rem ρ L - (D.W1 ρ L + D.W2 ρ L)) (D.w_rem ρ L)).re +
      (inner ℂ (D.W1 ρ L) (D.w_rem ρ L)).re +
      (inner ℂ (D.W2 ρ L - D.V2f ρ L) (D.w_rem ρ L)).re +
      (inner ℂ (D.V2f ρ L) (D.w_rem ρ L)).re := by
    have hvec : D.w_rem ρ L =
        (D.w_rem ρ L - (D.W1 ρ L + D.W2 ρ L)) + D.W1 ρ L + (D.W2 ρ L - D.V2f ρ L) + D.V2f ρ L := by
      abel
    have hsq : ‖D.w_rem ρ L‖ ^ 2 = (inner ℂ (D.w_rem ρ L) (D.w_rem ρ L)).re := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hsplit_inner : inner ℂ (D.w_rem ρ L) (D.w_rem ρ L) =
        inner ℂ ((D.w_rem ρ L - (D.W1 ρ L + D.W2 ρ L)) + D.W1 ρ L +
          (D.W2 ρ L - D.V2f ρ L) + D.V2f ρ L) (D.w_rem ρ L) :=
      congrArg (fun v : H => inner ℂ v (D.w_rem ρ L)) hvec
    rw [hsq, hsplit_inner]
    simp only [inner_add_left, Complex.add_re]
  rw [hdecomp]
  have hb1 : (inner ℂ (D.w_rem ρ L - (D.W1 ρ L + D.W2 ρ L)) (D.w_rem ρ L)).re ≤
      D.C_split ^ 2 * (ρ / D.c2) ^ (-(1 / 2 : ℝ)) := by
    have hcs := le_trans (le_abs_self _) (le_trans (Complex.abs_re_le_norm _)
      (norm_inner_le_norm (𝕜 := ℂ) (D.w_rem ρ L - (D.W1 ρ L + D.W2 ρ L)) (D.w_rem ρ L)))
    calc
      _ ≤ ‖D.w_rem ρ L - (D.W1 ρ L + D.W2 ρ L)‖ * ‖D.w_rem ρ L‖ := hcs
      _ ≤ (D.C_split * (ρ / D.c2) ^ (-(1 / 2 : ℝ))) * D.C_split :=
        mul_le_mul hsp hw_bdd (norm_nonneg _) (by positivity [D.hC_split, D.hc2])
      _ = D.C_split ^ 2 * (ρ / D.c2) ^ (-(1 / 2 : ℝ)) := by ring
  have hb2 : (inner ℂ (D.W1 ρ L) (D.w_rem ρ L)).re ≤ D.C_split * (ρ / D.c2)⁻¹ + δ / 3 :=
    le_trans (le_abs_self _) hW1
  have hb3 : (inner ℂ (D.W2 ρ L - D.V2f ρ L) (D.w_rem ρ L)).re ≤
      D.C_split ^ 2 * ((ρ / D.c2) ^ (-(1 / 3 : ℝ)) + Real.exp (-D.c1 * Real.sqrt ρ)) + δ / 3 := by
    have hcs := le_trans (le_abs_self _) (le_trans (Complex.abs_re_le_norm _)
      (norm_inner_le_norm (𝕜 := ℂ) (D.W2 ρ L - D.V2f ρ L) (D.w_rem ρ L)))
    have hmul : ‖D.W2 ρ L - D.V2f ρ L‖ * ‖D.w_rem ρ L‖ ≤
        (D.C_split * ((ρ / D.c2) ^ (-(1 / 3 : ℝ)) + Real.exp (-D.c1 * Real.sqrt ρ)) +
          δ / (3 * (D.C_split + 1))) * D.C_split :=
      mul_le_mul hW2 hw_bdd (norm_nonneg _) (by positivity [D.hC_split, D.hc2])
    have herr : δ / (3 * (D.C_split + 1)) * D.C_split ≤ δ / 3 := by
      have hpos : 0 < 3 * (D.C_split + 1) := by linarith [D.hC_split]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [D.hC_split]
    calc
      _ ≤ _ := le_trans hcs hmul
      _ = D.C_split ^ 2 * ((ρ / D.c2) ^ (-(1 / 3 : ℝ)) + Real.exp (-D.c1 * Real.sqrt ρ)) +
            δ / (3 * (D.C_split + 1)) * D.C_split := by ring
      _ ≤ _ := by linarith
  have hb4 : (inner ℂ (D.V2f ρ L) (D.w_rem ρ L)).re ≤ D.C_split * Real.exp (-D.c1 * Real.sqrt ρ) + δ / 3 :=
    le_trans (le_abs_self _) hV2f
  have hmax_eq : max 1 ρ = ρ := max_eq_right hρ
  have hε_ge :
      D.C_split ^ 2 * (ρ / D.c2) ^ (-(1 / 2 : ℝ)) +
      D.C_split * (ρ / D.c2)⁻¹ +
      D.C_split ^ 2 * ((ρ / D.c2) ^ (-(1 / 3 : ℝ)) + Real.exp (-D.c1 * Real.sqrt ρ)) +
      D.C_split * Real.exp (-D.c1 * Real.sqrt ρ) ≤ ε_fun ρ := by
    dsimp [ε_fun]; rw [hmax_eq]; exact le_max_right _ _
  linarith

/-- Lemma 7.2(a) (Resolvent differentiation from the first resolvent identity):
For `z ∈ (2m - r_s, 2m)` and any `v : H0`, `HasDerivAt (fun x => S.R x v) (S.R z (S.R z v)) z`. -/
lemma lem_7_2a_resolvent_deriv {H0 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : ResolventSourceInputs H0) {z : ℝ} (hz1 : 2 * S.m - S.r_s < z) (hz2 : z < 2 * S.m)
    (v : H0) :
    HasDerivAt (fun x : ℝ => S.R x v) (S.R z (S.R z v)) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Tendsto (fun x : ℝ => S.R x (S.R z v)) (𝓝[≠] z) (𝓝 (S.R z (S.R z v))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (min (z - (2 * S.m - S.r_s)) ((2 * S.m - z) / 2))
      (ε * (2 * S.m - z) / (2 * (‖S.R z (S.R z v)‖ + 1)))
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity [show 0 < 2 * S.m - z by linarith])
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ)] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hδ1 : δ ≤ z - (2 * S.m - S.r_s) :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ2 : δ ≤ (2 * S.m - z) / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hx1 : 2 * S.m - S.r_s < x := by linarith [(abs_lt.mp hx).1]
    have hx2 : x < 2 * S.m := by linarith [(abs_lt.mp hx).2]
    have hgap : (2 * S.m - z) / 2 ≤ 2 * S.m - x := by linarith [(abs_lt.mp hx).2]
    have hdiff : S.R x (S.R z v) - S.R z (S.R z v) = ((x - z : ℝ) : ℂ) • S.R x (S.R z (S.R z v)) := by
      have h := congr_arg (fun T : H0 →L[ℂ] H0 => T (S.R z v)) (S.hR_id x z hx1 hx2 hz1 hz2)
      simpa using h
    rw [dist_eq_norm, hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := S.hR_norm x hx1 hx2 (S.R z (S.R z v))
    have hinv : (2 * S.m - x)⁻¹ ≤ 2 / (2 * S.m - z) := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]
      have hpos : 0 < 2 * S.m - z := by linarith
      rw [mul_div_assoc', one_le_div hpos]; linarith
    have h2 : ‖S.R x (S.R z (S.R z v))‖ ≤ (2 / (2 * S.m - z)) * ‖S.R z (S.R z v)‖ :=
      le_trans h1 (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
    have h3 : |x - z| * ‖S.R x (S.R z (S.R z v))‖ ≤ |x - z| * ((2 / (2 * S.m - z)) * ‖S.R z (S.R z v)‖) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 : |x - z| < ε * (2 * S.m - z) / (2 * (‖S.R z (S.R z v)‖ + 1)) :=
      lt_of_lt_of_le hx (min_le_right _ _)
    have h5 : |x - z| * ((2 / (2 * S.m - z)) * (‖S.R z (S.R z v)‖ + 1)) < ε := by
      have hpos1 : 0 < 2 * (‖S.R z (S.R z v)‖ + 1) := by positivity
      have hpos2 : 0 < 2 * S.m - z := by linarith
      have hm := (lt_div_iff₀ hpos1).mp h4
      have hrew : |x - z| * ((2 / (2 * S.m - z)) * (‖S.R z (S.R z v)‖ + 1)) =
          (|x - z| * (2 * (‖S.R z (S.R z v)‖ + 1))) / (2 * S.m - z) := by ring
      rw [hrew, div_lt_iff₀ hpos2]; linarith
    have h6 : |x - z| * ((2 / (2 * S.m - z)) * ‖S.R z (S.R z v)‖) ≤
        |x - z| * ((2 / (2 * S.m - z)) * (‖S.R z (S.R z v)‖ + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity [show 0 < 2 * S.m - z by linarith])
    linarith
  refine hcont.congr' ?_
  have hmem : Set.Ioo (2 * S.m - S.r_s) (2 * S.m) ∈ 𝓝 z := Ioo_mem_nhds hz1 hz2
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x ⟨hx1, hx2⟩ hne
  have hne' : x - z ≠ 0 := sub_ne_zero.mpr hne
  have hdiff : S.R x v - S.R z v = ((x - z : ℝ) : ℂ) • S.R x (S.R z v) := by
    have h := congr_arg (fun T : H0 →L[ℂ] H0 => T v) (S.hR_id x z hx1 hx2 hz1 hz2)
    simpa using h
  rw [slope_def_module, hdiff]
  have hsm : ((x - z : ℝ) : ℂ) • S.R x (S.R z v) = (x - z : ℝ) • S.R x (S.R z v) :=
    (Complex.coe_smul (x - z) (S.R x (S.R z v))).symm
  rw [hsm, smul_smul, inv_mul_cancel₀ hne', one_smul]

/-- Lemma 7.2(b) (Derivative identity `J_0'(z) = ‖u_z‖² + O(1 + ‖u_z‖)` proved from Eq. (7.3)
and the first resolvent identity):
`∃ dJ, HasDerivAt S.J0 dJ z ∧ |dJ - (S.uNorm z)^2| ≤ (S.C_w + 2 * S.m * S.C_w) * (1 + S.uNorm z)`. -/
theorem lem_7_2b_J0_hasDeriv {H0 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : ResolventSourceInputs H0) {z : ℝ} (hz1 : 2 * S.m - S.r_s < z) (hz2 : z < 2 * S.m) :
    ∃ dJ : ℝ, HasDerivAt S.J0 dJ z ∧
      |dJ - (S.uNorm z) ^ 2| ≤ (S.C_w + 2 * S.m * S.C_w) * (1 + S.uNorm z) := by
  have hz0 : 0 < z := by linarith [S.hm, S.hr_s_lt]
  let ζ : ℝ → ℝ := fun x => x ^ 2 / 4 - S.m ^ 2
  have hζ_in : -(S.m ^ 2) < ζ z ∧ ζ z ≤ 0 := by dsimp [ζ]; constructor <;> nlinarith [S.hm]
  have hζ_deriv : HasDerivAt ζ (z / 2) z := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    convert (hp.div_const 4).sub_const (S.m ^ 2) using 1; ring
  rcases S.hwBar_deriv (ζ z) hζ_in.1 hζ_in.2 with ⟨hw_d, hw_b⟩
  let w : ℝ → H0 := fun x => S.wBar (ζ x)
  let w' : H0 := (z / 2 : ℝ) • S.wBar' (ζ z)
  have hw_deriv : HasDerivAt w w' z := by
    simpa only [w, w', Function.comp_def] using hw_d.scomp z hζ_deriv
  -- Differentiate `S.uVec x = S.R x (w x)` at `z`!
  have hu_deriv : HasDerivAt S.uVec (S.R z (S.uVec z) + S.R z w') z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := (hasDerivAt_iff_tendsto_slope.mp (lem_7_2a_resolvent_deriv S hz1 hz2 (w z)))
    have h2 : Tendsto (fun x : ℝ => S.R x (slope w z x)) (𝓝[≠] z) (𝓝 (S.R z w')) := by
      have hsw : Tendsto (slope w z) (𝓝[≠] z) (𝓝 w') := hasDerivAt_iff_tendsto_slope.mp hw_deriv
      have hRw' : Tendsto (fun x : ℝ => S.R x w') (𝓝[≠] z) (𝓝 (S.R z w')) :=
        ((lem_7_2a_resolvent_deriv S hz1 hz2 w').continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev1 := (Metric.tendsto_nhds.mp hRw') (ε / 2) (by linarith)
      have hgap_pos : 0 < 2 * S.m - z := by linarith
      have hev2 := (Metric.tendsto_nhds.mp hsw) (ε * (2 * S.m - z) / 4) (by positivity)
      let δ : ℝ := min (z - (2 * S.m - S.r_s)) ((2 * S.m - z) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      filter_upwards [hev1, hev2, nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ)] with x hx1 hx2 hxb
      rw [Metric.mem_ball, Real.dist_eq] at hxb
      have hxlo : 2 * S.m - S.r_s < x := by linarith [(abs_lt.mp hxb).1, min_le_left (z - (2 * S.m - S.r_s)) ((2 * S.m - z) / 2)]
      have hxhi : x < 2 * S.m := by linarith [(abs_lt.mp hxb).2, min_le_right (z - (2 * S.m - S.r_s)) ((2 * S.m - z) / 2)]
      have hgap : (2 * S.m - z) / 2 ≤ 2 * S.m - x := by linarith [(abs_lt.mp hxb).2, min_le_right (z - (2 * S.m - S.r_s)) ((2 * S.m - z) / 2)]
      rw [dist_eq_norm] at hx1 hx2 ⊢
      have hsplit : S.R x (slope w z x) - S.R z w' =
          S.R x (slope w z x - w') + (S.R x w' - S.R z w') := by rw [map_sub]; abel
      rw [hsplit]
      have htri := norm_add_le (S.R x (slope w z x - w')) (S.R x w' - S.R z w')
      have hR_le : ‖S.R x (slope w z x - w')‖ ≤ (2 / (2 * S.m - z)) * ‖slope w z x - w'‖ := by
        have h := S.hR_norm x hxlo hxhi (slope w z x - w')
        have hinv : (2 * S.m - x)⁻¹ ≤ 2 / (2 * S.m - z) := by
          rw [inv_le_iff_one_le_mul₀' (by linarith), mul_div_assoc', one_le_div hgap_pos]; linarith
        exact le_trans h (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
      have hmul : (2 / (2 * S.m - z)) * ‖slope w z x - w'‖ < ε / 2 := by
        have h := mul_lt_mul_of_pos_left hx2 (by positivity : 0 < 2 / (2 * S.m - z))
        have hval : 2 / (2 * S.m - z) * (ε * (2 * S.m - z) / 4) = ε / 2 := by
          field_simp [hgap_pos.ne']; ring
        linarith
      linarith
    have hsum := h1.add h2
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hne
    rw [slope_def_module, slope_def_module, slope_def_module]
    dsimp [ResolventSourceInputs.uVec, w, ζ]
    rw [show (S.R x) ((x - z)⁻¹ • (S.wBar (x ^ 2 / 4 - S.m ^ 2) - S.wBar (z ^ 2 / 4 - S.m ^ 2))) =
        (x - z)⁻¹ • ((S.R x) (S.wBar (x ^ 2 / 4 - S.m ^ 2)) - (S.R x) (S.wBar (z ^ 2 / 4 - S.m ^ 2))) by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul, map_sub], ← smul_add]
    congr 1; abel
  -- Differentiate `inner ℂ (w x) (S.uVec x)` via slope identity, take `.re`, and add `S.h_an`:
  have hinner_d : HasDerivAt (fun x : ℝ => inner ℂ (w x) (S.uVec x))
      (inner ℂ w' (S.uVec z) + inner ℂ (w z) (S.R z (S.uVec z) + S.R z w')) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hsw : Tendsto (slope w z) (𝓝[≠] z) (𝓝 w') := hasDerivAt_iff_tendsto_slope.mp hw_deriv
    have hsu : Tendsto (slope S.uVec z) (𝓝[≠] z) (𝓝 (S.R z (S.uVec z) + S.R z w')) :=
      hasDerivAt_iff_tendsto_slope.mp hu_deriv
    have hu_cont : Tendsto S.uVec (𝓝[≠] z) (𝓝 (S.uVec z)) :=
      hu_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim1 : Tendsto (fun x : ℝ => inner ℂ (slope w z x) (S.uVec x)) (𝓝[≠] z)
        (𝓝 (inner ℂ w' (S.uVec z))) := hsw.inner hu_cont
    have hlim2 : Tendsto (fun x : ℝ => inner ℂ (w z) (slope S.uVec z x)) (𝓝[≠] z)
        (𝓝 (inner ℂ (w z) (S.R z (S.uVec z) + S.R z w'))) := tendsto_const_nhds.inner hsu
    refine (hlim1.add hlim2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [slope_def_module]
    have hsmL : inner ℂ ((x - z)⁻¹ • (w x - w z)) (S.uVec x) =
        ((x - z)⁻¹ : ℝ) • inner ℂ (w x - w z) (S.uVec x) := by
      rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul]
    have hsmR : inner ℂ (w z) ((x - z)⁻¹ • (S.uVec x - S.uVec z)) =
        ((x - z)⁻¹ : ℝ) • inner ℂ (w z) (S.uVec x - S.uVec z) := by
      rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]
    rw [hsmL, hsmR, ← smul_add, inner_sub_left, inner_sub_right]
    congr 1; ring
  have hre_d : HasDerivAt (fun x : ℝ => (inner ℂ (w x) (S.uVec x)).re)
      (inner ℂ w' (S.uVec z) + inner ℂ (w z) (S.R z (S.uVec z) + S.R z w')).re z := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hinner_d
  rcases S.hh_an_deriv z hz1 hz2 with ⟨hhan_d, hhan_b⟩
  have hsum_d := hhan_d.add hre_d
  have hJ0_d : HasDerivAt S.J0 (S.h_an' z +
      (inner ℂ w' (S.uVec z) + inner ℂ (w z) (S.R z (S.uVec z) + S.R z w')).re) z := by
    refine hsum_d.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hz1 hz2] with x ⟨hx1, hx2⟩
    exact S.hJ0_eq_res x hx1 hx2
  -- Simplify the inner products via `S.hR_symm`!
  have hsym1 : inner ℂ (w z) (S.R z (S.uVec z)) = ((S.uNorm z : ℂ) ^ 2) := by
    rw [S.hR_symm z hz1 hz2]
    change inner ℂ (S.uVec z) (S.uVec z) = _
    rw [inner_self_eq_norm_sq_to_K]; rfl
  have hsym2 : (inner ℂ (w z) (S.R z w')).re = (inner ℂ w' (S.uVec z)).re := by
    rw [S.hR_symm z hz1 hz2]
    change (inner ℂ (S.uVec z) w').re = (inner ℂ w' (S.uVec z)).re
    rw [← inner_conj_symm, Complex.conj_re]
  refine ⟨_, hJ0_d, ?_⟩
  have hval : S.h_an' z + (inner ℂ w' (S.uVec z) + inner ℂ (w z) (S.R z (S.uVec z) + S.R z w')).re -
      (S.uNorm z) ^ 2 = S.h_an' z + 2 * (inner ℂ w' (S.uVec z)).re := by
    rw [inner_add_right, Complex.add_re, Complex.add_re, hsym1, hsym2]
    have hre_sq : ((S.uNorm z : ℂ) ^ 2).re = (S.uNorm z) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre_sq]; ring
  rw [hval]
  have hw'_norm : ‖w'‖ ≤ S.m * S.C_w := by
    dsimp [w']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith : z / 2 ≤ S.m) hw_b (norm_nonneg _) S.hm.le
  have hip : |(inner ℂ w' (S.uVec z)).re| ≤ S.m * S.C_w * S.uNorm z := by
    have h1 := le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) w' (S.uVec z))
    exact le_trans h1 (mul_le_mul_of_nonneg_right hw'_norm (norm_nonneg _))
  have htri := abs_add_le (S.h_an' z) (2 * (inner ℂ w' (S.uVec z)).re)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  have hnn : 0 ≤ S.uNorm z := norm_nonneg _
  nlinarith [S.hC_w, S.hm]

/-- Lemma 7.2(c) (Monotonicity of `‖R z (wBar 0)‖` and bounded difference `|‖u_z‖ - ‖R z (wBar 0)‖| ≤ C_w m`
proved directly from `hR_id`, `hR_symm`, `hR_pos`, `hR_norm`, and `hwBar_deriv`): -/
theorem lem_7_2c_u0Norm_mono_and_diff {H0 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : ResolventSourceInputs H0) :
    MonotoneOn (fun z : ℝ => ‖S.R z (S.wBar 0)‖) (Set.Ioo (2 * S.m - S.r_s) (2 * S.m)) ∧
    (∀ z : ℝ, 2 * S.m - S.r_s < z → z < 2 * S.m →
      |S.uNorm z - ‖S.R z (S.wBar 0)‖| ≤ S.C_w * S.m) := by
  constructor
  · intro z₁ hz₁ z₂ hz₂ hle
    -- Commutativity `R z₂ (R z₁ x) = R z₁ (R z₂ x)` from `hR_id`!
    by_cases heq : z₁ = z₂
    · rw [heq]
    · have hlt : z₁ < z₂ := lt_of_le_of_ne hle heq
      have hcomm : (S.R z₂).comp (S.R z₁) = (S.R z₁).comp (S.R z₂) := by
        have h1 := S.hR_id z₂ z₁ hz₂.1 hz₂.2 hz₁.1 hz₁.2
        have h2 := S.hR_id z₁ z₂ hz₁.1 hz₁.2 hz₂.1 hz₂.2
        have hsum : ((z₂ - z₁ : ℝ) : ℂ) • (S.R z₂).comp (S.R z₁) =
            ((z₂ - z₁ : ℝ) : ℂ) • (S.R z₁).comp (S.R z₂) := by
          have hneg : S.R z₂ - S.R z₁ = -(S.R z₁ - S.R z₂) := by abel
          rw [h1, h2] at hneg
          have hsc : -(((z₁ - z₂ : ℝ) : ℂ) • (S.R z₁).comp (S.R z₂)) =
              ((z₂ - z₁ : ℝ) : ℂ) • (S.R z₁).comp (S.R z₂) := by
            rw [← neg_smul]; congr 1; push_cast; ring
          rwa [hsc] at hneg
        have hne : ((z₂ - z₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hlt).ne'
        exact smul_right_injective _ hne hsum
      set x := S.wBar 0
      have hdiff_v : S.R z₂ x - S.R z₁ x = ((z₂ - z₁ : ℝ) : ℂ) • S.R z₂ (S.R z₁ x) := by
        have h := congr_arg (fun T : H0 →L[ℂ] H0 => T x) (S.hR_id z₂ z₁ hz₂.1 hz₂.2 hz₁.1 hz₁.2)
        simpa using h
      have hsq_diff : ‖S.R z₂ x‖ ^ 2 - ‖S.R z₁ x‖ ^ 2 =
          (z₂ - z₁) * ((inner ℂ (S.R z₂ x) (S.R z₁ (S.R z₂ x))).re +
            (inner ℂ (S.R z₁ x) (S.R z₂ (S.R z₁ x))).re) := by
        have h1 : ‖S.R z₂ x‖ ^ 2 - ‖S.R z₁ x‖ ^ 2 =
            (inner ℂ (S.R z₂ x - S.R z₁ x) (S.R z₂ x + S.R z₁ x)).re := by
          rw [inner_sub_left, inner_add_right, inner_add_right]
          simp only [Complex.sub_re, Complex.add_re, inner_self_eq_norm_sq_to_K]
          have hsym : (inner ℂ (S.R z₁ x) (S.R z₂ x)).re = (inner ℂ (S.R z₂ x) (S.R z₁ x)).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          change ‖S.R z₂ x‖ ^ 2 - ‖S.R z₁ x‖ ^ 2 =
            (((‖S.R z₂ x‖ : ℝ) : ℂ) ^ 2).re + (inner ℂ (S.R z₂ x) (S.R z₁ x)).re -
            ((inner ℂ (S.R z₁ x) (S.R z₂ x)).re + (((‖S.R z₁ x‖ : ℝ) : ℂ) ^ 2).re)
          simp only [← Complex.ofReal_pow, Complex.ofReal_re, hsym]; ring
        rw [h1, hdiff_v, inner_smul_left, inner_add_right]
        have hconj : starRingEnd ℂ ((z₂ - z₁ : ℝ) : ℂ) = ((z₂ - z₁ : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [hconj, Complex.re_ofReal_mul, Complex.add_re]
        have hc1 : (inner ℂ (S.R z₂ (S.R z₁ x)) (S.R z₂ x)).re =
            (inner ℂ (S.R z₂ x) (S.R z₁ (S.R z₂ x))).re := by
          have hco : S.R z₂ (S.R z₁ x) = S.R z₁ (S.R z₂ x) :=
            congr_arg (fun T : H0 →L[ℂ] H0 => T x) hcomm
          rw [hco, ← inner_conj_symm, Complex.conj_re]
        have hc2 : (inner ℂ (S.R z₂ (S.R z₁ x)) (S.R z₁ x)).re =
            (inner ℂ (S.R z₁ x) (S.R z₂ (S.R z₁ x))).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        rw [hc1, hc2]
      have hpos1 := S.hR_pos z₁ hz₁.1 hz₁.2 (S.R z₂ x)
      have hpos2 := S.hR_pos z₂ hz₂.1 hz₂.2 (S.R z₁ x)
      have hsq_le : ‖S.R z₁ x‖ ^ 2 ≤ ‖S.R z₂ x‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (S.R z₁ x), norm_nonneg (S.R z₂ x)]
  · intro z hz1 hz2
    have hz0 : 0 < z := by linarith [S.hm, S.hr_s_lt]
    set ζ : ℝ := z ^ 2 / 4 - S.m ^ 2
    have hζ_neg : ζ < 0 := by dsimp [ζ]; nlinarith [S.hm]
    have hζ_gt : -(S.m ^ 2) < ζ := by dsimp [ζ]; nlinarith [S.hm]
    -- MVT on `S.wBar` over `[ζ, 0]`: `‖S.wBar ζ - S.wBar 0‖ ≤ S.C_w * (0 - ζ)`.
    have hmvt : ‖S.wBar ζ - S.wBar 0‖ ≤ S.C_w * (0 - ζ) := by
      have hdiff_on : ∀ t ∈ Set.Icc ζ 0, HasDerivWithinAt S.wBar (S.wBar' t) (Set.Icc ζ 0) t :=
        fun t ht => (S.hwBar_deriv t (lt_of_lt_of_le hζ_gt ht.1) ht.2).1.hasDerivWithinAt
      have hbound_on : ∀ t ∈ Set.Icc ζ 0, ‖S.wBar' t‖ ≤ S.C_w :=
        fun t ht => (S.hwBar_deriv t (lt_of_lt_of_le hζ_gt ht.1) ht.2).2
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_on hbound_on
        (convex_Icc ζ 0) (Set.right_mem_Icc.mpr hζ_neg.le) (Set.left_mem_Icc.mpr hζ_neg.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_neg hζ_neg] at h
      linarith
    have hnorm_diff : |S.uNorm z - ‖S.R z (S.wBar 0)‖| ≤ ‖S.R z (S.wBar ζ - S.wBar 0)‖ := by
      rw [map_sub]
      exact abs_norm_sub_norm_le (S.R z (S.wBar ζ)) (S.R z (S.wBar 0))
    have hR := S.hR_norm z hz1 hz2 (S.wBar ζ - S.wBar 0)
    have h2m_pos : 0 < 2 * S.m - z := sub_pos.mpr hz2
    have hcalc : (2 * S.m - z)⁻¹ * (S.C_w * (0 - ζ)) = S.C_w * ((2 * S.m + z) / 4) := by
      dsimp [ζ]; field_simp [h2m_pos.ne']; ring
    have hle1 : (2 * S.m - z)⁻¹ * ‖S.wBar ζ - S.wBar 0‖ ≤ S.C_w * S.m := by
      calc
        (2 * S.m - z)⁻¹ * ‖S.wBar ζ - S.wBar 0‖
            ≤ (2 * S.m - z)⁻¹ * (S.C_w * (0 - ζ)) :=
              mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr h2m_pos).le
        _ = S.C_w * ((2 * S.m + z) / 4) := hcalc
        _ ≤ S.C_w * S.m := mul_le_mul_of_nonneg_left (by linarith) S.hC_w
    exact le_trans hnorm_diff (le_trans hR hle1)

/-- Lemma 7.2 (`shp12:source`):
From `J_0(z) → 0` as `z ↑ 2m` and `-J_0(z) ≥ c κ(z)` near `2m`, using `lem_7_2b_J0_hasDeriv`
and `lem_7_2c_u0Norm_mono_and_diff` (both proved from the first resolvent identity and Eq. (7.3)),
prove `‖u_z‖₀ → ∞` as `z ↑ 2m`. -/
theorem lem_7_2_source {H0 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : ResolventSourceInputs H0)
    (hJ0_tendsto : Tendsto S.J0 (𝓝[<] (2 * S.m)) (𝓝 0))
    (hJ0_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * S.m), c * relKappa S.m z ≤ -S.J0 z) :
    Tendsto S.uNorm (𝓝[<] (2 * S.m)) atTop := by
  rcases hJ0_lower with ⟨c, hc, hlow⟩
  rcases lem_7_2c_u0Norm_mono_and_diff S with ⟨hu0Norm_mono, hu0Norm_diff⟩
  let C_src : ℝ := S.C_w + 2 * S.m * S.C_w
  have hC_src : 0 ≤ C_src := by positivity [S.hC_w, S.hm]
  let C_diff : ℝ := S.C_w * S.m
  have hC_diff : 0 ≤ C_diff := by positivity [S.hC_w, S.hm]
  have hu0_unbdd : ∀ M : ℝ, ∃ z ∈ Set.Ioo (2 * S.m - S.r_s) (2 * S.m), M < ‖S.R z (S.wBar 0)‖ := by
    intro M
    by_contra hbdd
    push Not at hbdd
    let U : ℝ := max 0 M + C_diff
    have hU : 0 ≤ U := add_nonneg (le_max_left _ _) hC_diff
    let K : ℝ := U ^ 2 + C_src * (1 + U)
    have hK : 0 ≤ K := by positivity
    have hderiv_le : ∀ z ∈ Set.Ioo (2 * S.m - S.r_s) (2 * S.m),
        ∃ dJ : ℝ, HasDerivAt S.J0 dJ z ∧ ‖dJ‖ ≤ K := by
      intro z hz
      rcases lem_7_2b_J0_hasDeriv S hz.1 hz.2 with ⟨dJ, hdJ, herr⟩
      have hu_le : S.uNorm z ≤ U := by
        have hdiff := (abs_le.mp (hu0Norm_diff z hz.1 hz.2)).2
        have hm := hbdd z hz
        dsimp [U, C_diff]
        linarith [le_max_right (0 : ℝ) M]
      have hdJ_abs : |dJ| ≤ K := by
        have h1 : |dJ| ≤ (S.uNorm z) ^ 2 + C_src * (1 + S.uNorm z) := by
          have := (abs_le.mp herr).2
          have := (abs_le.mp herr).1
          have hnn : 0 ≤ (S.uNorm z) ^ 2 := sq_nonneg _
          have hun : 0 ≤ S.uNorm z := norm_nonneg _
          have hnn2 : 0 ≤ C_src * (1 + S.uNorm z) := mul_nonneg hC_src (by linarith)
          rw [abs_le]; constructor <;> linarith
        have h2 : (S.uNorm z) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        dsimp [K]
        nlinarith [hu_le]
      exact ⟨dJ, hdJ, by simpa [Real.norm_eq_abs] using hdJ_abs⟩
    -- By MVT on `[z, y] ⊂ (2m - r_s, 2m)`, `|J0 z - J0 y| ≤ K * (y - z)`. Let `y ↑ 2m`:
    -- `|J0 z| ≤ K * (2m - z)` for all `z ∈ (2m - r_s, 2m)`!
    have hJ0_lip : ∀ z ∈ Set.Ioo (2 * S.m - S.r_s) (2 * S.m), |S.J0 z| ≤ K * (2 * S.m - z) := by
      intro z hz
      have hstep : ∀ y : ℝ, z < y → y < 2 * S.m → |S.J0 z - S.J0 y| ≤ K * (y - z) := by
        intro y hzy hy2m
        have hconv : Convex ℝ (Set.Icc z y) := convex_Icc z y
        have hdiff_on : ∀ x ∈ Set.Icc z y,
            HasDerivWithinAt S.J0 (deriv S.J0 x) (Set.Icc z y) x := by
          intro x hx
          rcases hderiv_le x ⟨lt_of_lt_of_le hz.1 hx.1, lt_of_le_of_lt hx.2 hy2m⟩ with ⟨dJ, hdJ, _⟩
          rw [hdJ.deriv]
          exact hdJ.hasDerivWithinAt
        have hbound_on : ∀ x ∈ Set.Icc z y, ‖deriv S.J0 x‖ ≤ K := by
          intro x hx
          rcases hderiv_le x ⟨lt_of_lt_of_le hz.1 hx.1, lt_of_le_of_lt hx.2 hy2m⟩ with ⟨dJ, hdJ, hle⟩
          rwa [hdJ.deriv]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          hdiff_on hbound_on hconv (Set.left_mem_Icc.mpr hzy.le) (Set.right_mem_Icc.mpr hzy.le)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (S.J0 y), abs_of_pos (sub_pos.mpr hzy)] at hmvt
        exact hmvt
      -- Let `y ↑ 2m`: `|J0 z - J0 y| → |J0 z|` and `K * (y - z) → K * (2m - z)`!
      have hlhs : Tendsto (fun y : ℝ => |S.J0 z - S.J0 y|) (𝓝[<] (2 * S.m)) (𝓝 |S.J0 z|) := by
        have h1 : Tendsto (fun y : ℝ => S.J0 z - S.J0 y) (𝓝[<] (2 * S.m)) (𝓝 (S.J0 z - 0)) :=
          tendsto_const_nhds.sub hJ0_tendsto
        simpa using h1.abs
      have hrhs : Tendsto (fun y : ℝ => K * (y - z)) (𝓝[<] (2 * S.m)) (𝓝 (K * (2 * S.m - z))) := by
        have h1 : Tendsto (fun y : ℝ => y - z) (𝓝[<] (2 * S.m)) (𝓝 (2 * S.m - z)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (2 * S.m)) (𝓝 (2 * S.m))).sub tendsto_const_nhds
        exact h1.const_mul K
      apply le_of_tendsto_of_tendsto hlhs hrhs
      filter_upwards [Ioo_mem_nhdsLT hz.2] with y hy
      exact hstep y hy.1 hy.2
    -- Contradict `c * relKappa m z ≤ -J0 z ≤ |J0 z| ≤ K * (2m - z)`!
    have hcontra : ∀ᶠ (z : ℝ) in 𝓝[<] (2 * S.m),
        c ^ 2 * (S.m / 2) ≤ K ^ 2 * (2 * S.m - z) := by
      filter_upwards [hlow, Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)]
        with z hcz hz
      have hlip := hJ0_lip z hz
      have hκ_pos : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm, S.hr_s_lt, hz.1, hz.2])
      have h1 : c * relKappa S.m z ≤ K * (2 * S.m - z) :=
        le_trans hcz (le_trans (neg_le_abs _) hlip)
      have hsq : (c * relKappa S.m z) ^ 2 ≤ (K * (2 * S.m - z)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc.le hκ_pos.le) h1 2
      have hκsq : (relKappa S.m z) ^ 2 = (2 * S.m - z) * (2 * S.m + z) / 4 := by
        unfold relKappa; rw [Real.sq_sqrt (by nlinarith [S.hm, S.hr_s_lt, hz.1, hz.2])]; ring
      rw [mul_pow, mul_pow, hκsq] at hsq
      have hpos : 0 < 2 * S.m - z := sub_pos.mpr hz.2
      have h2m_ge : 2 * S.m ≤ 2 * S.m + z := by linarith [S.hm, S.hr_s_lt, hz.1]
      have h3 : c ^ 2 * (S.m / 2) * (2 * S.m - z) ≤ K ^ 2 * (2 * S.m - z) * (2 * S.m - z) := by
        have h3a : S.m / 2 * (2 * S.m - z) ≤ (2 * S.m - z) * (2 * S.m + z) / 4 := by nlinarith
        have h3b := mul_le_mul_of_nonneg_left h3a (sq_nonneg c)
        nlinarith [hsq]
      nlinarith
    have hrhs_lim : Tendsto (fun z : ℝ => K ^ 2 * (2 * S.m - z)) (𝓝[<] (2 * S.m)) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => 2 * S.m - z) (𝓝[<] (2 * S.m)) (𝓝 (2 * S.m - 2 * S.m)) :=
        tendsto_const_nhds.sub nhdsWithin_le_nhds
      simpa using h1.const_mul (K ^ 2)
    have hle0 : c ^ 2 * (S.m / 2) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hcontra
    have hpos0 : 0 < c ^ 2 * (S.m / 2) := by positivity [S.hm]
    linarith
  -- Now `u0Norm` is monotone and unbounded above on `(2m - r_s, 2m)`, so `uNorm → +∞` as `z ↑ 2m`!
  rw [tendsto_atTop]
  intro M
  rcases hu0_unbdd (M + C_diff) with ⟨z0, hz0, hMz0⟩
  filter_upwards [Ioo_mem_nhdsLT hz0.2] with z hz
  have hmono := hu0Norm_mono hz0 ⟨lt_trans hz0.1 hz.1, hz.2⟩ hz.1.le
  have hdiff := (abs_le.mp (hu0Norm_diff z (lt_trans hz0.1 hz.1) hz.2)).1
  linarith

/-- Pure calculus ODE integration (Section 7.5 Step 3, `d = 1`):
If `J0(z) < 0` on `(2m - r, 2m)` and `(d/dz)(-1/J0(z)) / (1 / (32 Z² κ³)) → 1` as `z ↑ 2m`,
then `κ * (-1 / J0(2 √(m² - κ²))) → 1 / (16 m Z²)` as `κ → 0⁺`.
Proved cleanly via MVT (`monotoneOn_of_deriv_nonneg` / `antitoneOn_of_deriv_nonpos`) — NO
integrability assumption on `J0'` is required! -/
theorem lem_7_7_ode_integration_1d {m Z r : ℝ} (hm : 0 < m) (hZ : 0 < Z) (hr : 0 < r)
    (_hr_lt : r < m) {J0 : ℝ → ℝ}
    (hJ0_neg : ∀ z : ℝ, 2 * m - r < z → z < 2 * m → J0 z < 0)
    (hJ0_diff : ∀ z : ℝ, 2 * m - r < z → z < 2 * m → DifferentiableAt ℝ J0 z)
    (hODE : Tendsto
      (fun z : ℝ => (deriv J0 z / (J0 z) ^ 2) / (greenNormSq 1 (relKappa m z) / (8 * Z ^ 2)))
      (𝓝[<] (2 * m)) (𝓝 1)) :
    Tendsto
      (fun κ : ℝ => κ * (-(1 / J0 (2 * Real.sqrt (m ^ 2 - κ ^ 2)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (16 * m * Z ^ 2))) := by
  let zOf : ℝ → ℝ := fun κ => 2 * Real.sqrt (m ^ 2 - κ ^ 2)
  let g : ℝ → ℝ := fun κ => -(1 / J0 (zOf κ))
  have hA : 0 < 16 * m * Z ^ 2 := by positivity
  -- Show `zOf : (0, κ_max) → (2m - r, 2m)` and `zOf κ ↑ 2m` as `κ ↓ 0`.
  have hzOf_lim : Tendsto zOf (𝓝[>] (0 : ℝ)) (𝓝[<] (2 * m)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Continuous zOf := by dsimp [zOf]; fun_prop
      have hval : zOf 0 = 2 * m := by dsimp [zOf]; rw [zero_pow (by decide), sub_zero, Real.sqrt_sq hm.le]
      simpa [hval] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm] with κ ⟨hκ0, hκm⟩
      show 2 * Real.sqrt (m ^ 2 - κ ^ 2) < 2 * m
      have hlt : Real.sqrt (m ^ 2 - κ ^ 2) < m := by
        rw [Real.sqrt_lt' hm]; nlinarith
      linarith
  -- Compute `HasDerivAt g (g' κ) κ` and show `-g' κ / (1 / (16 m Z² κ²)) → 1` as `κ ↓ 0`!
  have hratio_lim :
      Tendsto
        (fun κ : ℝ =>
          (deriv J0 (zOf κ) / (J0 (zOf κ)) ^ 2) * (2 * κ / Real.sqrt (m ^ 2 - κ ^ 2)) /
            (1 / (16 * m * Z ^ 2 * κ ^ 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcomp := hODE.comp hzOf_lim
    have hsqrt_lim : Tendsto (fun κ : ℝ => m / Real.sqrt (m ^ 2 - κ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hden : Tendsto (fun κ : ℝ => Real.sqrt (m ^ 2 - κ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
        have hc : Continuous (fun κ : ℝ => Real.sqrt (m ^ 2 - κ ^ 2)) := by fun_prop
        have hv : Real.sqrt (m ^ 2 - (0 : ℝ) ^ 2) = m := by simp [Real.sqrt_sq hm.le]
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hv] at h0
      have h1 := (tendsto_const_nhds (x := m)).div hden hm.ne'
      rwa [div_self hm.ne'] at h1
    have hmul := hcomp.mul hsqrt_lim
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with κ ⟨hκ0, hκm⟩
    have hsub : 0 < m ^ 2 - κ ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (m ^ 2 - κ ^ 2) := Real.sqrt_pos.mpr hsub
    have hrel : relKappa m (zOf κ) = κ := by
      unfold relKappa; dsimp [zOf]
      rw [mul_pow, Real.sq_sqrt hsub.le]
      have : m ^ 2 - 2 ^ 2 * (m ^ 2 - κ ^ 2) / 4 = κ ^ 2 := by ring
      rw [this, Real.sqrt_sq hκ0.le]
    simp only [Function.comp_def, hrel, greenNormSq, ↓reduceIte]
    field_simp [hκ0.ne', hZ.ne', hm.ne', hsq_pos.ne']; ring
  -- Now prove `Tendsto (fun κ => κ * g κ) (𝓝[>] 0) (𝓝 (1 / (16 m Z²)))` via `Metric.tendsto_nhds`!
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε * (16 * m * Z ^ 2) / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hband := hratio_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ)
  have hz_in : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), 2 * m - r < zOf κ ∧ zOf κ < 2 * m :=
    hzOf_lim.eventually (Ioo_mem_nhdsLT (by linarith : 2 * m - r < 2 * m))
  have hall := hband.and (hz_in.and (Ioo_mem_nhdsGT hm))
  rw [eventually_nhdsWithin_iff] at hall
  rcases Metric.mem_nhds_iff.mp hall with ⟨κ1, hκ1, hball⟩
  let κ0 : ℝ := κ1 / 2
  have hκ0 : 0 < κ0 := by dsimp [κ0]; linarith
  -- For every `t ∈ (0, κ0]`, `g` has derivative `- (J0' / J0²) * (2 t / √(m²-t²))` lying in
  -- `[-(1+δ)/(16 m Z² t²), -(1-δ)/(16 m Z² t²)]`!
  have hg_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) κ0,
      HasDerivAt g
        (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)))) t ∧
      (1 - δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)) ≤
        (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) ∧
      (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) ≤
        (1 + δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)) := by
    intro t ⟨ht0, htκ0⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) κ1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      dsimp [κ0] at htκ0; linarith
    rcases hball hmem ht0 with ⟨hrat, ⟨hzlo, hzhi⟩, ⟨_, htm⟩⟩
    have hsub : 0 < m ^ 2 - t ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (m ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hsub
    have hJneg : J0 (zOf t) < 0 := hJ0_neg (zOf t) hzlo hzhi
    have hJdiff : HasDerivAt J0 (deriv J0 (zOf t)) (zOf t) := (hJ0_diff (zOf t) hzlo hzhi).hasDerivAt
    have hz_d : HasDerivAt zOf (-(2 * t / Real.sqrt (m ^ 2 - t ^ 2))) t := by
      have h1 : HasDerivAt (fun x : ℝ => m ^ 2 - x ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub (m ^ 2)
      have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (m ^ 2 - x ^ 2))
          (1 / (2 * Real.sqrt (m ^ 2 - t ^ 2)) * -(2 * t)) t := by
        simpa only [Function.comp_def] using (hasDerivAt_sqrt_of_pos hsub).comp t h1
      have h2 := hsq.const_mul 2
      convert h2 using 1
      field_simp [hsq_pos.ne']
    have hcomp : HasDerivAt (fun x : ℝ => J0 (zOf x))
        (deriv J0 (zOf t) * -(2 * t / Real.sqrt (m ^ 2 - t ^ 2))) t := by
      simpa only [Function.comp_def] using hJdiff.comp t hz_d
    have hinv : HasDerivAt (fun x : ℝ => (J0 (zOf x))⁻¹)
        (-(deriv J0 (zOf t) * -(2 * t / Real.sqrt (m ^ 2 - t ^ 2))) / (J0 (zOf t)) ^ 2) t :=
      hcomp.inv hJneg.ne
    have hneg_inv : HasDerivAt g
        (-(-(deriv J0 (zOf t) * -(2 * t / Real.sqrt (m ^ 2 - t ^ 2))) / (J0 (zOf t)) ^ 2)) t := by
      have heq : g = fun x => -((J0 (zOf x))⁻¹) := by ext x; simp [g, one_div]
      rw [heq]; exact hinv.neg
    have hderiv_clean : HasDerivAt g
        (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)))) t := by
      convert hneg_inv using 1; ring
    rw [Real.dist_eq, abs_lt] at hrat
    have hden_pos : 0 < 1 / (16 * m * Z ^ 2 * t ^ 2) := by positivity
    have hlo : 1 - δ ≤ (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) /
        (1 / (16 * m * Z ^ 2 * t ^ 2)) := by linarith
    have hhi : (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) /
        (1 / (16 * m * Z ^ 2 * t ^ 2)) ≤ 1 + δ := by linarith
    exact ⟨hderiv_clean, (le_div_iff₀ hden_pos).mp hlo, (div_le_iff₀ hden_pos).mp hhi⟩
  -- MVT comparison on `[κ, κ0]` with `h_lo(t) = g(t) - (1-δ)/(16 m Z² t)` and `h_hi(t) = g(t) - (1+δ)/(16 m Z² t)`!
  have hcomp_bounds : ∀ κ : ℝ, 0 < κ → κ ≤ κ0 →
      g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0) + (1 - δ) / (16 * m * Z ^ 2 * κ) ≤ g κ ∧
      g κ ≤ g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0) + (1 + δ) / (16 * m * Z ^ 2 * κ) := by
    intro κ hκp hκle
    let hlo : ℝ → ℝ := fun t => g t - (1 - δ) / (16 * m * Z ^ 2 * t)
    let hhi : ℝ → ℝ := fun t => g t - (1 + δ) / (16 * m * Z ^ 2 * t)
    have hlo_anti : AntitoneOn hlo (Set.Icc κ κ0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc κ κ0)
      · exact ContinuousOn.sub
          (fun t ht => ((hg_deriv t ⟨lt_of_lt_of_le hκp ht.1, ht.2⟩).1.continuousAt).continuousWithinAt)
          (ContinuousOn.div continuousOn_const (by fun_prop)
            (fun t ht => by have : 0 < t := lt_of_lt_of_le hκp ht.1; positivity))
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        have hd1 := (hg_deriv t ht').1
        have hd2 : HasDerivAt (fun x : ℝ => (1 - δ) / (16 * m * Z ^ 2 * x))
            (-((1 - δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)))) t := by
          have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t :=
            hasDerivAt_inv ht'.1.ne'
          have hsc := hinv.const_mul ((1 - δ) / (16 * m * Z ^ 2))
          have heq : (fun x : ℝ => (1 - δ) / (16 * m * Z ^ 2 * x)) =
              fun x => ((1 - δ) / (16 * m * Z ^ 2)) * x⁻¹ := by ext x; ring
          rw [heq]
          convert hsc using 1; field_simp [hA.ne', ht'.1.ne']
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        rcases hg_deriv t ht' with ⟨hd1, hge, _⟩
        have hd2 : HasDerivAt (fun x : ℝ => (1 - δ) / (16 * m * Z ^ 2 * x))
            (-((1 - δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)))) t := by
          have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t :=
            hasDerivAt_inv ht'.1.ne'
          have hsc := hinv.const_mul ((1 - δ) / (16 * m * Z ^ 2))
          have heq : (fun x : ℝ => (1 - δ) / (16 * m * Z ^ 2 * x)) =
              fun x => ((1 - δ) / (16 * m * Z ^ 2)) * x⁻¹ := by ext x; ring
          rw [heq]
          convert hsc using 1; field_simp [hA.ne', ht'.1.ne']
        have hdh : HasDerivAt hlo
            (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2))) -
              -((1 - δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)))) t := hd1.sub hd2
        rw [hdh.deriv]
        linarith
    have hhi_mono : MonotoneOn hhi (Set.Icc κ κ0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc κ κ0)
      · exact ContinuousOn.sub
          (fun t ht => ((hg_deriv t ⟨lt_of_lt_of_le hκp ht.1, ht.2⟩).1.continuousAt).continuousWithinAt)
          (ContinuousOn.div continuousOn_const (by fun_prop)
            (fun t ht => by have : 0 < t := lt_of_lt_of_le hκp ht.1; positivity))
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        have hd1 := (hg_deriv t ht').1
        have hd2 : HasDerivAt (fun x : ℝ => (1 + δ) / (16 * m * Z ^ 2 * x))
            (-((1 + δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)))) t := by
          have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t :=
            hasDerivAt_inv ht'.1.ne'
          have hsc := hinv.const_mul ((1 + δ) / (16 * m * Z ^ 2))
          have heq : (fun x : ℝ => (1 + δ) / (16 * m * Z ^ 2 * x)) =
              fun x => ((1 + δ) / (16 * m * Z ^ 2)) * x⁻¹ := by ext x; ring
          rw [heq]
          convert hsc using 1; field_simp [hA.ne', ht'.1.ne']
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        rcases hg_deriv t ht' with ⟨hd1, _, hle⟩
        have hd2 : HasDerivAt (fun x : ℝ => (1 + δ) / (16 * m * Z ^ 2 * x))
            (-((1 + δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)))) t := by
          have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t :=
            hasDerivAt_inv ht'.1.ne'
          have hsc := hinv.const_mul ((1 + δ) / (16 * m * Z ^ 2))
          have heq : (fun x : ℝ => (1 + δ) / (16 * m * Z ^ 2 * x)) =
              fun x => ((1 + δ) / (16 * m * Z ^ 2)) * x⁻¹ := by ext x; ring
          rw [heq]
          convert hsc using 1; field_simp [hA.ne', ht'.1.ne']
        have hdh : HasDerivAt hhi
            (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2))) -
              -((1 + δ) * (1 / (16 * m * Z ^ 2 * t ^ 2)))) t := hd1.sub hd2
        rw [hdh.deriv]
        linarith
    have h1 := hlo_anti (Set.left_mem_Icc.mpr hκle) (Set.right_mem_Icc.mpr hκle) hκle
    have h2 := hhi_mono (Set.left_mem_Icc.mpr hκle) (Set.right_mem_Icc.mpr hκle) hκle
    dsimp [hlo, hhi] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Multiply by `κ` and take `κ` small enough that `|const| * κ < ε / 2`!
  let M_c : ℝ := max |g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0)|
                     |g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0)| + 1
  have hM_c : 0 < M_c := by
    dsimp [M_c]
    linarith [le_max_left |g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0)| |g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0)|,
      abs_nonneg (g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0))]
  have hmem_fin : Set.Ioo (0 : ℝ) (min κ0 (ε / (2 * M_c))) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hκ0 (by positivity))
  filter_upwards [hmem_fin] with κ ⟨hκp, hκlt⟩
  have hκle : κ ≤ κ0 := (lt_of_lt_of_le hκlt (min_le_left _ _)).le
  have hκM : κ < ε / (2 * M_c) := lt_of_lt_of_le hκlt (min_le_right _ _)
  rcases hcomp_bounds κ hκp hκle with ⟨hlo, hhi⟩
  have hδ_le : δ / (16 * m * Z ^ 2) ≤ ε / 2 := by
    have h1 : δ ≤ ε * (16 * m * Z ^ 2) / 2 := min_le_right _ _
    rw [div_le_iff₀ hA]; linarith
  have hMκ : M_c * κ < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * M_c)).mp hκM
    linarith
  have hlo_mul := mul_le_mul_of_nonneg_left hlo hκp.le
  have hhi_mul := mul_le_mul_of_nonneg_left hhi hκp.le
  have hsimp1 : κ * ((1 - δ) / (16 * m * Z ^ 2 * κ)) = (1 - δ) / (16 * m * Z ^ 2) := by
    field_simp [hκp.ne', hA.ne']
  have hsimp2 : κ * ((1 + δ) / (16 * m * Z ^ 2 * κ)) = (1 + δ) / (16 * m * Z ^ 2) := by
    field_simp [hκp.ne', hA.ne']
  have hc1 : -M_c ≤ g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0) := by
    have : |g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0)| ≤ M_c := by
      dsimp [M_c]; linarith [le_max_left |g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0)| |g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0)|]
    exact (abs_le.mp this).1
  have hc2 : g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0) ≤ M_c := by
    have : |g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0)| ≤ M_c := by
      dsimp [M_c]; linarith [le_max_right |g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0)| |g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0)|]
    exact (abs_le.mp this).2
  rw [Real.dist_eq, abs_lt]
  have hsub_lo : κ * g κ - 1 / (16 * m * Z ^ 2) ≥ -M_c * κ - δ / (16 * m * Z ^ 2) := by
    have : κ * (g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0) + (1 - δ) / (16 * m * Z ^ 2 * κ)) =
        κ * (g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0)) + (1 - δ) / (16 * m * Z ^ 2) := by
      rw [mul_add, hsimp1]
    have h1 : -M_c * κ ≤ κ * (g κ0 - (1 - δ) / (16 * m * Z ^ 2 * κ0)) := by nlinarith
    have h2 : (1 - δ) / (16 * m * Z ^ 2) = 1 / (16 * m * Z ^ 2) - δ / (16 * m * Z ^ 2) := by ring
    linarith
  have hsub_hi : κ * g κ - 1 / (16 * m * Z ^ 2) ≤ M_c * κ + δ / (16 * m * Z ^ 2) := by
    have : κ * (g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0) + (1 + δ) / (16 * m * Z ^ 2 * κ)) =
        κ * (g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0)) + (1 + δ) / (16 * m * Z ^ 2) := by
      rw [mul_add, hsimp2]
    have h1 : κ * (g κ0 - (1 + δ) / (16 * m * Z ^ 2 * κ0)) ≤ M_c * κ := by nlinarith
    have h2 : (1 + δ) / (16 * m * Z ^ 2) = 1 / (16 * m * Z ^ 2) + δ / (16 * m * Z ^ 2) := by ring
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Pure calculus ODE integration (Section 7.5 Step 3, `d = 2`):
If `J0(z) < 0` on `(2m - r, 2m)` and `(d/dz)(-1/J0(z)) / (1 / (32 π Z² κ²)) → 1` as `z ↑ 2m`,
then `(-1 / J0(2 √(m² - κ²))) / log(1 / κ) → 1 / (16 π m Z²)` as `κ → 0⁺`. -/
theorem lem_7_7_ode_integration_2d {m Z r : ℝ} (hm : 0 < m) (hZ : 0 < Z) (hr : 0 < r)
    (_hr_lt : r < m) {J0 : ℝ → ℝ}
    (hJ0_neg : ∀ z : ℝ, 2 * m - r < z → z < 2 * m → J0 z < 0)
    (hJ0_diff : ∀ z : ℝ, 2 * m - r < z → z < 2 * m → DifferentiableAt ℝ J0 z)
    (hODE : Tendsto
      (fun z : ℝ => (deriv J0 z / (J0 z) ^ 2) / (greenNormSq 2 (relKappa m z) / (8 * Z ^ 2)))
      (𝓝[<] (2 * m)) (𝓝 1)) :
    Tendsto
      (fun κ : ℝ => (-(1 / J0 (2 * Real.sqrt (m ^ 2 - κ ^ 2)))) / Real.log (1 / κ))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (16 * Real.pi * m * Z ^ 2))) := by
  let zOf : ℝ → ℝ := fun κ => 2 * Real.sqrt (m ^ 2 - κ ^ 2)
  let g : ℝ → ℝ := fun κ => -(1 / J0 (zOf κ))
  have hA : 0 < 16 * Real.pi * m * Z ^ 2 := by positivity [Real.pi_pos]
  have hzOf_lim : Tendsto zOf (𝓝[>] (0 : ℝ)) (𝓝[<] (2 * m)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Continuous zOf := by dsimp [zOf]; fun_prop
      have hval : zOf 0 = 2 * m := by dsimp [zOf]; rw [zero_pow (by decide), sub_zero, Real.sqrt_sq hm.le]
      simpa [hval] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm] with κ ⟨hκ0, hκm⟩
      show 2 * Real.sqrt (m ^ 2 - κ ^ 2) < 2 * m
      have hlt : Real.sqrt (m ^ 2 - κ ^ 2) < m := by rw [Real.sqrt_lt' hm]; nlinarith
      linarith
  have hratio_lim :
      Tendsto
        (fun κ : ℝ =>
          (deriv J0 (zOf κ) / (J0 (zOf κ)) ^ 2) * (2 * κ / Real.sqrt (m ^ 2 - κ ^ 2)) /
            (1 / (16 * Real.pi * m * Z ^ 2 * κ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcomp := hODE.comp hzOf_lim
    have hsqrt_lim : Tendsto (fun κ : ℝ => m / Real.sqrt (m ^ 2 - κ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hden : Tendsto (fun κ : ℝ => Real.sqrt (m ^ 2 - κ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
        have hc : Continuous (fun κ : ℝ => Real.sqrt (m ^ 2 - κ ^ 2)) := by fun_prop
        have hv : Real.sqrt (m ^ 2 - (0 : ℝ) ^ 2) = m := by simp [Real.sqrt_sq hm.le]
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hv] at h0
      have h1 := (tendsto_const_nhds (x := m)).div hden hm.ne'
      rwa [div_self hm.ne'] at h1
    have hmul := hcomp.mul hsqrt_lim
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with κ ⟨hκ0, hκm⟩
    have hsub : 0 < m ^ 2 - κ ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (m ^ 2 - κ ^ 2) := Real.sqrt_pos.mpr hsub
    have hrel : relKappa m (zOf κ) = κ := by
      unfold relKappa; dsimp [zOf]
      rw [mul_pow, Real.sq_sqrt hsub.le]
      have : m ^ 2 - 2 ^ 2 * (m ^ 2 - κ ^ 2) / 4 = κ ^ 2 := by ring
      rw [this, Real.sqrt_sq hκ0.le]
    simp only [Function.comp_def, hrel, greenNormSq, OfNat.ofNat_ne_one, ↓reduceIte]
    field_simp [hκ0.ne', hZ.ne', hm.ne', Real.pi_ne_zero, hsq_pos.ne']; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε * (16 * Real.pi * m * Z ^ 2) / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hband := hratio_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ)
  have hz_in : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), 2 * m - r < zOf κ ∧ zOf κ < 2 * m :=
    hzOf_lim.eventually (Ioo_mem_nhdsLT (by linarith : 2 * m - r < 2 * m))
  have hall' := hband.and (hz_in.and (Ioo_mem_nhdsGT (lt_min hm zero_lt_one)))
  rw [eventually_nhdsWithin_iff] at hall'
  rcases Metric.mem_nhds_iff.mp hall' with ⟨κ1, hκ1, hball⟩
  let κ0 : ℝ := min (κ1 / 2) (1 / 2)
  have hκ0 : 0 < κ0 := lt_min (by linarith) (by norm_num)
  have hg_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) κ0,
      HasDerivAt g
        (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)))) t ∧
      (1 - δ) * (1 / (16 * Real.pi * m * Z ^ 2 * t)) ≤
        (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) ∧
      (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) ≤
        (1 + δ) * (1 / (16 * Real.pi * m * Z ^ 2 * t)) := by
    intro t ⟨ht0, htκ0⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) κ1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      have : t ≤ κ1 / 2 := le_trans htκ0 (min_le_left _ _)
      linarith
    rcases hball hmem ht0 with ⟨hrat, ⟨hzlo, hzhi⟩, ⟨_, htmin⟩⟩
    have htm : t < m := lt_of_lt_of_le htmin (min_le_left _ _)
    have hsub : 0 < m ^ 2 - t ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (m ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hsub
    have hJneg : J0 (zOf t) < 0 := hJ0_neg (zOf t) hzlo hzhi
    have hJdiff : HasDerivAt J0 (deriv J0 (zOf t)) (zOf t) := (hJ0_diff (zOf t) hzlo hzhi).hasDerivAt
    have hz_d : HasDerivAt zOf (-(2 * t / Real.sqrt (m ^ 2 - t ^ 2))) t := by
      have h1 : HasDerivAt (fun x : ℝ => m ^ 2 - x ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub (m ^ 2)
      have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (m ^ 2 - x ^ 2))
          (1 / (2 * Real.sqrt (m ^ 2 - t ^ 2)) * -(2 * t)) t := by
        simpa only [Function.comp_def] using (hasDerivAt_sqrt_of_pos hsub).comp t h1
      have h2 := hsq.const_mul 2
      convert h2 using 1; field_simp [hsq_pos.ne']
    have hcomp : HasDerivAt (fun x : ℝ => J0 (zOf x))
        (deriv J0 (zOf t) * -(2 * t / Real.sqrt (m ^ 2 - t ^ 2))) t := by
      simpa only [Function.comp_def] using hJdiff.comp t hz_d
    have hinv := hcomp.inv hJneg.ne
    have hneg_inv : HasDerivAt g
        (-(-(deriv J0 (zOf t) * -(2 * t / Real.sqrt (m ^ 2 - t ^ 2))) / (J0 (zOf t)) ^ 2)) t := by
      have heq : g = fun x => -((J0 (zOf x))⁻¹) := by ext x; simp [g, one_div]
      rw [heq]; exact hinv.neg
    have hderiv_clean : HasDerivAt g
        (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)))) t := by
      convert hneg_inv using 1; ring
    rw [Real.dist_eq, abs_lt] at hrat
    have hden_pos : 0 < 1 / (16 * Real.pi * m * Z ^ 2 * t) := by positivity [Real.pi_pos]
    have hlo : 1 - δ ≤ (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) /
        (1 / (16 * Real.pi * m * Z ^ 2 * t)) := by linarith
    have hhi : (deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2)) /
        (1 / (16 * Real.pi * m * Z ^ 2 * t)) ≤ 1 + δ := by linarith
    exact ⟨hderiv_clean, (le_div_iff₀ hden_pos).mp hlo, (div_le_iff₀ hden_pos).mp hhi⟩
  -- MVT comparison with `((1 ± δ) / (16 π m Z²)) * log(1 / t)`!
  have hcomp_bounds : ∀ κ : ℝ, 0 < κ → κ ≤ κ0 →
      g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0) +
        ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ) ≤ g κ ∧
      g κ ≤ g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0) +
        ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ) := by
    intro κ hκp hκle
    let hlo : ℝ → ℝ := fun t => g t - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / t)
    let hhi : ℝ → ℝ := fun t => g t - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / t)
    have hlog_deriv : ∀ t : ℝ, 0 < t → HasDerivAt (fun x : ℝ => Real.log (1 / x)) (-(1 / t)) t := by
      intro t ht
      have h1 : (fun x : ℝ => Real.log (1 / x)) = fun x => (-1 : ℝ) * Real.log x := by
        ext x; simp [Real.log_inv]
      rw [h1]
      have h2 := (Real.hasDerivAt_log ht.ne').const_mul (-1 : ℝ)
      convert h2 using 1; ring
    have hlo_anti : AntitoneOn hlo (Set.Icc κ κ0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc κ κ0)
      · exact ContinuousOn.sub
          (fun t ht => ((hg_deriv t ⟨lt_of_lt_of_le hκp ht.1, ht.2⟩).1.continuousAt).continuousWithinAt)
          (ContinuousOn.mul continuousOn_const
            (fun t ht => ((hlog_deriv t (lt_of_lt_of_le hκp ht.1)).continuousAt).continuousWithinAt))
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        exact ((hg_deriv t ht').1.sub ((hlog_deriv t ht'.1).const_mul _)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        rcases hg_deriv t ht' with ⟨hd1, hge, _⟩
        have hdh : HasDerivAt hlo
            (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2))) -
              ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * -(1 / t)) t :=
          hd1.sub ((hlog_deriv t ht'.1).const_mul _)
        rw [hdh.deriv]
        have hrew : ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * -(1 / t) =
            -((1 - δ) * (1 / (16 * Real.pi * m * Z ^ 2 * t))) := by ring
        linarith
    have hhi_mono : MonotoneOn hhi (Set.Icc κ κ0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc κ κ0)
      · exact ContinuousOn.sub
          (fun t ht => ((hg_deriv t ⟨lt_of_lt_of_le hκp ht.1, ht.2⟩).1.continuousAt).continuousWithinAt)
          (ContinuousOn.mul continuousOn_const
            (fun t ht => ((hlog_deriv t (lt_of_lt_of_le hκp ht.1)).continuousAt).continuousWithinAt))
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        exact ((hg_deriv t ht').1.sub ((hlog_deriv t ht'.1).const_mul _)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioc (0 : ℝ) κ0 := ⟨lt_trans hκp ht.1, ht.2.le⟩
        rcases hg_deriv t ht' with ⟨hd1, _, hle⟩
        have hdh : HasDerivAt hhi
            (-((deriv J0 (zOf t) / (J0 (zOf t)) ^ 2) * (2 * t / Real.sqrt (m ^ 2 - t ^ 2))) -
              ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * -(1 / t)) t :=
          hd1.sub ((hlog_deriv t ht'.1).const_mul _)
        rw [hdh.deriv]
        have hrew : ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * -(1 / t) =
            -((1 + δ) * (1 / (16 * Real.pi * m * Z ^ 2 * t))) := by ring
        linarith
    have h1 := hlo_anti (Set.left_mem_Icc.mpr hκle) (Set.right_mem_Icc.mpr hκle) hκle
    have h2 := hhi_mono (Set.left_mem_Icc.mpr hκle) (Set.right_mem_Icc.mpr hκle) hκle
    dsimp [hlo, hhi] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Divide by `log(1/κ) → +∞`!
  let M_c : ℝ :=
    max |g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)|
        |g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)| + 1
  have hM_c : 0 < M_c := by
    dsimp [M_c]
    linarith [le_max_left |g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)|
      |g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)|,
      abs_nonneg (g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0))]
  have hlog_top : Tendsto (fun κ : ℝ => Real.log (1 / κ)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun κ : ℝ => (1 : ℝ) / κ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp h1
  have hlog_big : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), 2 * M_c / ε < Real.log (1 / κ) :=
    hlog_top.eventually (eventually_gt_atTop (2 * M_c / ε))
  filter_upwards [Ioo_mem_nhdsGT hκ0, hlog_big] with κ ⟨hκp, hκlt⟩ hloggt
  have hlog_pos : 0 < Real.log (1 / κ) := lt_trans (by positivity) hloggt
  rcases hcomp_bounds κ hκp hκlt.le with ⟨hlo, hhi⟩
  have hδ_le : δ / (16 * Real.pi * m * Z ^ 2) ≤ ε / 2 := by
    have h1 : δ ≤ ε * (16 * Real.pi * m * Z ^ 2) / 2 := min_le_right _ _
    rw [div_le_iff₀ hA]; linarith
  have hM_div : M_c / Real.log (1 / κ) < ε / 2 := by
    rw [div_lt_iff₀ hlog_pos]
    have := (div_lt_iff₀ hε).mp hloggt
    linarith
  have hc1 : -M_c ≤ g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0) := by
    have : |g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)| ≤ M_c := by
      dsimp [M_c]; linarith [le_max_left |g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)|
        |g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)|]
    exact (abs_le.mp this).1
  have hc2 : g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0) ≤ M_c := by
    have : |g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)| ≤ M_c := by
      dsimp [M_c]; linarith [le_max_right |g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)|
        |g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)|]
    exact (abs_le.mp this).2
  have hlo_d := div_le_div_of_nonneg_right hlo hlog_pos.le
  have hhi_d := div_le_div_of_nonneg_right hhi hlog_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne'] at hlo_d hhi_d
  have hdiv1 : -M_c / Real.log (1 / κ) ≤
      (g κ0 - ((1 - δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)) / Real.log (1 / κ) :=
    div_le_div_of_nonneg_right hc1 hlog_pos.le
  have hdiv2 :
      (g κ0 - ((1 + δ) / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ0)) / Real.log (1 / κ) ≤
      M_c / Real.log (1 / κ) :=
    div_le_div_of_nonneg_right hc2 hlog_pos.le
  rw [Real.dist_eq, abs_lt]
  have hs1 : (1 - δ) / (16 * Real.pi * m * Z ^ 2) =
      1 / (16 * Real.pi * m * Z ^ 2) - δ / (16 * Real.pi * m * Z ^ 2) := by ring
  have hs2 : (1 + δ) / (16 * Real.pi * m * Z ^ 2) =
      1 / (16 * Real.pi * m * Z ^ 2) + δ / (16 * Real.pi * m * Z ^ 2) := by ring
  rw [neg_div] at hdiv1
  exact ⟨by linarith, by linarith⟩

/-- Step 5 of Theorem 7.1(ii) (2D Poisson-to-`L²` limit):
Given `poissonMean2D s δ₁ κ → -1` as `κ → 0⁺` and `‖s k‖ ≤ 1` a.e., prove
`scat2DMean s ε = (1 / ε) ∫_0^ε ‖s(k) + 1‖² dk → 0` as `ε → 0⁺`. -/
theorem thm_7_1_poisson_to_L2_2d {s : ℝ → ℂ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hs_meas : AEStronglyMeasurable s volume)
    (hs_le_one : ∀ᵐ k : ℝ ∂volume, 0 < k → ‖s k‖ ≤ 1)
    (hpm_neg1 : Tendsto (fun κ : ℝ => poissonMean2D s δ₁ κ) (𝓝[>] (0 : ℝ)) (𝓝 (-1))) :
    Tendsto (scat2DMean s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Notice `poissonMean2D (fun _ => 1) δ₁ κ = (2 / π) arctan(δ₁ / κ) → 1`, so
  -- `G(κ) := (2 / π) arctan(δ₁ / κ) + poissonMean2D s δ₁ κ → 0`!
  let G : ℝ → ℝ := fun κ => (2 / Real.pi) * Real.arctan (δ₁ / κ) + poissonMean2D s δ₁ κ
  have hG_lim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have harc : Tendsto (fun κ : ℝ => (2 / Real.pi) * Real.arctan (δ₁ / κ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hdiv : Tendsto (fun κ : ℝ => δ₁ / κ) (𝓝[>] (0 : ℝ)) atTop := by
        have h1 : Tendsto (fun κ : ℝ => κ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
        simpa [div_eq_mul_inv] using h1.const_mul_atTop hδ₁
      have h2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
      have h3 := h2.const_mul (2 / Real.pi)
      have hval : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
      simpa [hval, Function.comp_def] using h3
    simpa [G] using harc.add hpm_neg1
  have h2piG : Tendsto (fun ε : ℝ => 2 * Real.pi * G ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hG_lim.const_mul (2 * Real.pi)
  refine squeeze_zero' ?_ ?_ h2piG
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    unfold scat2DMean
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun k _ => sq_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT hδ₁] with ε ⟨hε0, hεδ₁⟩
    -- Compute `∫_0^{δ₁} 1 / (k² + ε²) dk = (1 / ε) arctan (δ₁ / ε)`!
    have hint1 : IntegrableOn (fun k : ℝ => 1 / (k ^ 2 + ε ^ 2)) (Set.Ioo (0 : ℝ) δ₁) volume := by
      have hc : ContinuousOn (fun k : ℝ => 1 / (k ^ 2 + ε ^ 2)) (Set.Icc 0 δ₁) :=
        ContinuousOn.div continuousOn_const (by fun_prop) (fun k _ => by positivity)
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have heval1 : (∫ k in Set.Ioo (0 : ℝ) δ₁, 1 / (k ^ 2 + ε ^ 2)) = (1 / ε) * Real.arctan (δ₁ / ε) := by
      have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) δ₁,
          HasDerivAt (fun x : ℝ => (1 / ε) * Real.arctan (x / ε)) (1 / (k ^ 2 + ε ^ 2)) k := by
        intro k _
        have h1 : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) k := (hasDerivAt_id k).div_const ε
        have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / ε)) (1 / (1 + (k / ε) ^ 2) * (1 / ε)) k := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (k / ε)).comp k h1
        have h3 := h2.const_mul (1 / ε)
        have hval : 1 / ε * (1 / (1 + (k / ε) ^ 2) * (1 / ε)) = 1 / (k ^ 2 + ε ^ 2) := by
          have hd1 : 0 < k ^ 2 + ε ^ 2 := by positivity
          have hd2 : 0 < 1 + (k / ε) ^ 2 := by positivity
          field_simp [hε0.ne', hd1.ne', hd2.ne']; ring
        rwa [hval] at h3
      have hint_iv : IntervalIntegrable (fun k : ℝ => 1 / (k ^ 2 + ε ^ 2)) volume 0 δ₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hδ₁.le]; exact hint1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
      rw [intervalIntegral.integral_of_le hδ₁.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      simpa [zero_div, Real.arctan_zero] using hftc
    have hint_s : IntegrableOn (fun k : ℝ => (s k).re / (k ^ 2 + ε ^ 2)) (Set.Ioo (0 : ℝ) δ₁) volume := by
      have hinv : Continuous (fun k : ℝ => (k ^ 2 + ε ^ 2)⁻¹) :=
        Continuous.inv₀ (by fun_prop) (fun k => by positivity)
      have hmeas : AEStronglyMeasurable (fun k : ℝ => (s k).re / (k ^ 2 + ε ^ 2))
          (volume.restrict (Set.Ioo (0 : ℝ) δ₁)) := by
        simpa [div_eq_mul_inv, Pi.mul_def] using
          (Complex.continuous_re.comp_aestronglyMeasurable hs_meas.restrict).mul hinv.aestronglyMeasurable
      refine hint1.mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae hs_le_one, ae_restrict_mem measurableSet_Ioo] with k hle hk
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < k ^ 2 + ε ^ 2)]
      exact div_le_div_of_nonneg_right (le_trans (Complex.abs_re_le_norm _) (hle hk.1)) (by positivity)
    have hG_eq : G ε = (2 * ε / Real.pi) *
        ∫ k in Set.Ioo (0 : ℝ) δ₁, (1 + (s k).re) / (k ^ 2 + ε ^ 2) := by
      dsimp [G]; unfold poissonMean2D
      have h1 : (2 / Real.pi) * Real.arctan (δ₁ / ε) =
          (2 * ε / Real.pi) * ∫ k in Set.Ioo (0 : ℝ) δ₁, 1 / (k ^ 2 + ε ^ 2) := by
        rw [heval1]; field_simp [hε0.ne', Real.pi_ne_zero]
      rw [h1, ← mul_add, ← integral_add hint1 hint_s]
      congr 1; apply setIntegral_congr_fun measurableSet_Ioo
      intro k _; ring
    -- On `(0, ε) ⊆ (0, δ₁)`, `‖s k + 1‖² ≤ 2 (1 + Re(s k))` and `1 / (2 ε²) ≤ 1 / (k² + ε²)`.
    have hint_lhs : IntegrableOn (fun k : ℝ => ‖s k + 1‖ ^ 2) (Set.Ioo (0 : ℝ) ε) volume := by
      have hmeas : AEStronglyMeasurable (fun k : ℝ => ‖s k + 1‖ ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) ε)) :=
        ((hs_meas.restrict.add aestronglyMeasurable_const).norm).pow 2
      refine (integrableOn_const (C := (4 : ℝ)) (by simp [Real.volume_Ioo])).mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae hs_le_one, ae_restrict_mem measurableSet_Ioo] with k hle hk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have htri : ‖s k + 1‖ ≤ 2 := by
        have := norm_add_le (s k) 1
        have h1 := hle hk.1
        rw [norm_one] at this; linarith
      nlinarith [norm_nonneg (s k + 1)]
    have hint_mid : IntegrableOn (fun k : ℝ => (1 + (s k).re) / (k ^ 2 + ε ^ 2))
        (Set.Ioo (0 : ℝ) δ₁) volume := by
      have hadd : IntegrableOn (fun k : ℝ => 1 / (k ^ 2 + ε ^ 2) + (s k).re / (k ^ 2 + ε ^ 2))
          (Set.Ioo (0 : ℝ) δ₁) volume := hint1.add hint_s
      exact hadd.congr_fun (fun k _ => by ring) measurableSet_Ioo
    have hstep1 :
        (∫ k in Set.Ioo (0 : ℝ) ε, ‖s k + 1‖ ^ 2) ≤
          4 * ε ^ 2 * ∫ k in Set.Ioo (0 : ℝ) ε, (1 + (s k).re) / (k ^ 2 + ε ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_mono_ae_restrict hint_lhs
        ((hint_mid.mono_set (Set.Ioo_subset_Ioo_right hεδ₁.le)).const_mul (4 * ε ^ 2))
      filter_upwards [ae_restrict_of_ae hs_le_one, ae_restrict_mem measurableSet_Ioo] with k hle hk
      have hs1 := hle hk.1
      have hnorm_id : ‖s k + 1‖ ^ 2 = ‖s k‖ ^ 2 + 2 * (s k).re + 1 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
        ring
      have h2re : ‖s k + 1‖ ^ 2 ≤ 2 * (1 + (s k).re) := by
        have hsq1 : ‖s k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (s k)]
        linarith
      have h1re_nn : 0 ≤ 1 + (s k).re := by
        have := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hs1)).1
        linarith
      have hden_le : k ^ 2 + ε ^ 2 ≤ 2 * ε ^ 2 := by nlinarith [hk.1, hk.2]
      have hfrac : 2 ≤ 4 * ε ^ 2 / (k ^ 2 + ε ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc
        ‖s k + 1‖ ^ 2 ≤ 2 * (1 + (s k).re) := h2re
        _ ≤ (4 * ε ^ 2 / (k ^ 2 + ε ^ 2)) * (1 + (s k).re) :=
          mul_le_mul_of_nonneg_right hfrac h1re_nn
        _ = 4 * ε ^ 2 * ((1 + (s k).re) / (k ^ 2 + ε ^ 2)) := by ring
    have hstep2 :
        (∫ k in Set.Ioo (0 : ℝ) ε, (1 + (s k).re) / (k ^ 2 + ε ^ 2)) ≤
          ∫ k in Set.Ioo (0 : ℝ) δ₁, (1 + (s k).re) / (k ^ 2 + ε ^ 2) := by
      apply setIntegral_mono_set hint_mid
      · filter_upwards [ae_restrict_of_ae hs_le_one, ae_restrict_mem measurableSet_Ioo] with k hle hk
        have h1re : 0 ≤ 1 + (s k).re := by
          have := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) (hle hk.1))).1; linarith
        exact div_nonneg h1re (by positivity)
      · exact Eventually.of_forall (Set.Ioo_subset_Ioo_right hεδ₁.le)
    unfold scat2DMean
    rw [hG_eq]
    have h1 := mul_le_mul_of_nonneg_left (le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity)))
      (by positivity : 0 ≤ 1 / ε)
    have h2 : (1 / ε) * (4 * ε ^ 2 * ∫ k in Set.Ioo (0 : ℝ) δ₁, (1 + (s k).re) / (k ^ 2 + ε ^ 2)) =
        2 * Real.pi * ((2 * ε / Real.pi) * ∫ k in Set.Ioo (0 : ℝ) δ₁, (1 + (s k).re) / (k ^ 2 + ε ^ 2)) := by
      field_simp [hε0.ne', Real.pi_ne_zero]; ring
    linarith


/-- Short-range cutoff `gFar z ρ / √(greenNormSq d_sp κ) → 1` as `z ↑ 2m`, proved directly
from `hg_pythag` (`gFar² + gNear² = greenNormSq`) and `hgNear_bound` (`O(ρ/κ²)` in 1D,
`O(ρ²(1 + log²(1/κ)))` in 2D)! -/
theorem lem_7_4a_gFar_ratio {d_sp : ℕ} {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : SharpLimitInputs d_sp H H0) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    Tendsto (fun z : ℝ => S.gFar z ρ / Real.sqrt (greenNormSq d_sp (relKappa S.m z)))
      (𝓝[<] (2 * S.m)) (𝓝 1) := by
  have hκ_zero : Tendsto (fun z : ℝ => relKappa S.m z) (𝓝[<] (2 * S.m)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · unfold relKappa
      have hc : Continuous (fun z : ℝ => Real.sqrt (S.m ^ 2 - z ^ 2 / 4)) := by fun_prop
      have hv : Real.sqrt (S.m ^ 2 - (2 * S.m) ^ 2 / 4) = 0 := by
        have : S.m ^ 2 - (2 * S.m) ^ 2 / 4 = 0 := by ring
        rw [this, Real.sqrt_zero]
      simpa [hv] using (hc.tendsto (2 * S.m)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hm] : (0 : ℝ) < 2 * S.m)] with z ⟨hz0, hz2⟩
      exact Real.sqrt_pos.mpr (by nlinarith)
  -- Show `(gNear z ρ)² / greenNormSq d_sp κ → 0` as `z ↑ 2m`.
  have hnear_zero :
      Tendsto (fun z : ℝ => (S.gNear z ρ) ^ 2 / greenNormSq d_sp (relKappa S.m z))
        (𝓝[<] (2 * S.m)) (𝓝 0) := by
    rcases S.hd_sp with rfl | rfl
    · -- `d_sp = 1`: `(gNear² / (1/(4 κ³))) ≤ 4 C_gNear ρ κ → 0`.
      have hdom : Tendsto (fun z : ℝ => 4 * S.C_gNear * ρ * relKappa S.m z)
          (𝓝[<] (2 * S.m)) (𝓝 0) := by
        simpa using (hκ_zero.mono_right nhdsWithin_le_nhds).const_mul (4 * S.C_gNear * ρ)
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)] with z ⟨hz1, hz2⟩
        have hκp : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm, S.hr_s_lt])
        unfold greenNormSq; simp only [↓reduceIte]; positivity
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)] with z ⟨hz1, hz2⟩
        have hκp : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm, S.hr_s_lt])
        have hb := S.hgNear_bound z ρ hz1 hz2 hρ
        simp only [↓reduceIte] at hb
        unfold greenNormSq; simp only [↓reduceIte]
        have hdiv : (S.gNear z ρ) ^ 2 / (1 / (4 * relKappa S.m z ^ 3)) ≤
            (S.C_gNear * ρ / relKappa S.m z ^ 2) / (1 / (4 * relKappa S.m z ^ 3)) :=
          div_le_div_of_nonneg_right hb (by positivity)
        have hsimp : (S.C_gNear * ρ / relKappa S.m z ^ 2) / (1 / (4 * relKappa S.m z ^ 3)) =
            4 * S.C_gNear * ρ * relKappa S.m z := by
          field_simp [hκp.ne']
        linarith
    · -- `d_sp = 2`: `gNear² / (1/(4π κ²)) ≤ 4π C_gNear ρ² * (κ² + κ² log²(1/κ)) → 0`.
      have hdom : Tendsto (fun z : ℝ =>
          4 * Real.pi * S.C_gNear * ρ ^ 2 *
            ((relKappa S.m z) ^ 2 + (relKappa S.m z) * ((relKappa S.m z) * (Real.log (1 / relKappa S.m z)) ^ 2)))
          (𝓝[<] (2 * S.m)) (𝓝 0) := by
        have hκ0 : Tendsto (fun z : ℝ => relKappa S.m z) (𝓝[<] (2 * S.m)) (𝓝 0) :=
          hκ_zero.mono_right nhdsWithin_le_nhds
        have h1 : Tendsto (fun z : ℝ => (relKappa S.m z) ^ 2) (𝓝[<] (2 * S.m)) (𝓝 0) := by
          simpa using hκ0.pow 2
        have h2 : Tendsto (fun z : ℝ => relKappa S.m z * (Real.log (1 / relKappa S.m z)) ^ 2)
            (𝓝[<] (2 * S.m)) (𝓝 0) := tendsto_mul_sq_log_inv_zero.comp hκ_zero
        have h3 : Tendsto (fun z : ℝ => relKappa S.m z * (relKappa S.m z * (Real.log (1 / relKappa S.m z)) ^ 2))
            (𝓝[<] (2 * S.m)) (𝓝 0) := by simpa using hκ0.mul h2
        simpa using (h1.add h3).const_mul (4 * Real.pi * S.C_gNear * ρ ^ 2)
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)] with z ⟨hz1, hz2⟩
        have hκp : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm, S.hr_s_lt])
        unfold greenNormSq; simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]; positivity [Real.pi_pos]
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)] with z ⟨hz1, hz2⟩
        have hκp : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm, S.hr_s_lt])
        have hb := S.hgNear_bound z ρ hz1 hz2 hρ
        simp only [show (2 : ℕ) ≠ 1 by decide, ite_false] at hb
        unfold greenNormSq; simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
        have hdiv : (S.gNear z ρ) ^ 2 / (1 / (4 * Real.pi * relKappa S.m z ^ 2)) ≤
            (S.C_gNear * ρ ^ 2 * (1 + (Real.log (1 / relKappa S.m z)) ^ 2)) /
              (1 / (4 * Real.pi * relKappa S.m z ^ 2)) :=
          div_le_div_of_nonneg_right hb (by positivity [Real.pi_pos])
        have hsimp : (S.C_gNear * ρ ^ 2 * (1 + (Real.log (1 / relKappa S.m z)) ^ 2)) /
              (1 / (4 * Real.pi * relKappa S.m z ^ 2)) =
            4 * Real.pi * S.C_gNear * ρ ^ 2 *
              ((relKappa S.m z) ^ 2 + (relKappa S.m z) * ((relKappa S.m z) * (Real.log (1 / relKappa S.m z)) ^ 2)) := by
          field_simp [Real.pi_ne_zero, hκp.ne']
        linarith
  have hsqrt_lim : Tendsto
      (fun z : ℝ => Real.sqrt (1 - (S.gNear z ρ) ^ 2 / greenNormSq d_sp (relKappa S.m z)))
      (𝓝[<] (2 * S.m)) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ => 1 - (S.gNear z ρ) ^ 2 / greenNormSq d_sp (relKappa S.m z))
        (𝓝[<] (2 * S.m)) (𝓝 1) := by simpa using tendsto_const_nhds.sub hnear_zero
    simpa [Real.sqrt_one, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
  refine hsqrt_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)] with z ⟨hz1, hz2⟩
  have hκp : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm, S.hr_s_lt])
  have hgn_pos : 0 < greenNormSq d_sp (relKappa S.m z) := by
    unfold greenNormSq; split_ifs <;> positivity [Real.pi_pos]
  have hpy := S.hg_pythag z ρ hz1 hz2 hρ
  have hsub : 1 - (S.gNear z ρ) ^ 2 / greenNormSq d_sp (relKappa S.m z) =
      (S.gFar z ρ) ^ 2 / greenNormSq d_sp (relKappa S.m z) := by
    field_simp [hgn_pos.ne']; linarith
  rw [hsub, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (S.hgFar_nonneg z ρ)]

set_option maxHeartbeats 600000 in
/-- Section 7.5 Step 2 & Step 3 setup:
From `SharpLimitInputs d_sp H H0` together with `hJ0_tendsto : J_0 → 0` and `-J_0 ≥ c κ`,
combine `lem_7_2_source`, `prop_7_5_loose`, `hloose_norm`, `hloose_fiber`, `hfar_est`, and `lem_7_4a_gFar_ratio`
to prove the exact norm asymptotic Eq. (7.11) AND the threshold differential equation:
`(deriv J_0 z / (J_0 z)²) / (greenNormSq d_sp κ / (8 Z²)) → 1` as `z ↑ 2m`! -/
theorem lem_7_4_threshold_ode {d_sp : ℕ} {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : SharpLimitInputs d_sp H H0)
    (hJ0_tendsto : Tendsto S.J0 (𝓝[<] (2 * S.m)) (𝓝 0))
    (hJ0_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * S.m), c * relKappa S.m z ≤ -S.J0 z) :
    Tendsto
      (fun z : ℝ =>
        (S.uNorm z) ^ 2 / (((S.J0 z) ^ 2 / (8 * S.Z ^ 2)) * greenNormSq d_sp (relKappa S.m z)))
      (𝓝[<] (2 * S.m)) (𝓝 1) ∧
    Tendsto
      (fun z : ℝ =>
        (deriv S.J0 z / (S.J0 z) ^ 2) / (greenNormSq d_sp (relKappa S.m z) / (8 * S.Z ^ 2)))
      (𝓝[<] (2 * S.m)) (𝓝 1) := by
  have hu_blow : Tendsto S.uNorm (𝓝[<] (2 * S.m)) atTop :=
    lem_7_2_source S.toResolventSource hJ0_tendsto hJ0_lower
  set D := S.looseOfBlowup hu_blow
  rcases prop_7_5_loose D with ⟨ε_fun, hε_nn, hε_lim, hloose_sq⟩
  have hN0_eq : D.N0 = (S.Z ^ 2 / (4 * S.m ^ 2)) * Real.exp (-4 * S.t0 * S.m) := S.hloose_N0 hu_blow
  have hN0_pos : 0 < D.N0 := D.hN0
  -- Note `1 / κ(z) → +∞` as `z ↑ 2m`.
  have hL_top : Tendsto (fun z : ℝ => 1 / relKappa S.m z) (𝓝[<] (2 * S.m)) atTop := by
    have hκ0 : Tendsto (fun z : ℝ => relKappa S.m z) (𝓝[<] (2 * S.m)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · unfold relKappa
        have hc : Continuous (fun z : ℝ => Real.sqrt (S.m ^ 2 - z ^ 2 / 4)) := by fun_prop
        have hv : Real.sqrt (S.m ^ 2 - (2 * S.m) ^ 2 / 4) = 0 := by
          have : S.m ^ 2 - (2 * S.m) ^ 2 / 4 = 0 := by ring
          rw [this, Real.sqrt_zero]
        simpa [hv] using (hc.tendsto (2 * S.m)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hm] : (0 : ℝ) < 2 * S.m)] with z ⟨hz0, hz2⟩
        exact Real.sqrt_pos.mpr (by nlinarith)
    simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hκ0
  -- Step A: Show `((2 * N0)⁻¹ * (vFar z ρ / uNorm z)²)` is close to `1` for large `ρ` and `z ↑ 2m`!
  -- Specifically: `1 = ‖w‖² + o(1) = Re ⟨w, Vu⟩ + Re ⟨w, w - Vu⟩ + o(1)`,
  -- and `|Re ⟨w, w - Vu⟩| ≤ ‖w‖ * ‖w - Vu‖ ≤ (1 + o(1)) √(ε_fun ρ + δ)`!
  -- Step B: Combine with `hfar_est`: `|vFar z ρ / uNorm z - (e^{-2 t0 m}/(4m)) |J0 z| gFar z ρ / uNorm z| ≤ C_far / uNorm z + C_far1 / ρ`!
  -- Notice the constant identity:
  have hconst_id :
      (1 / Real.sqrt (2 * D.N0)) * (Real.exp (-2 * S.t0 * S.m) / (4 * S.m)) =
        1 / Real.sqrt (8 * S.Z ^ 2) := by
    have hsq_eq :
        ((1 / Real.sqrt (2 * D.N0)) * (Real.exp (-2 * S.t0 * S.m) / (4 * S.m))) ^ 2 =
          (1 / Real.sqrt (8 * S.Z ^ 2)) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, div_pow, one_pow,
          Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity [S.hZ]), hN0_eq,
          ← Real.exp_natCast_mul]
      have hexp_pos : 0 < Real.exp (-4 * S.t0 * S.m) := Real.exp_pos _
      have hexp_eq : Real.exp ((2 : ℕ) * (-2 * S.t0 * S.m)) = Real.exp (-4 * S.t0 * S.m) := by
        congr 1; push_cast; ring
      rw [hexp_eq]
      field_simp [S.hZ.ne', S.hm.ne', hexp_pos.ne']
      ring
    have hnn1 : 0 ≤ (1 / Real.sqrt (2 * D.N0)) * (Real.exp (-2 * S.t0 * S.m) / (4 * S.m)) := by
      positivity [S.hm]
    have hnn2 : 0 ≤ 1 / Real.sqrt (8 * S.Z ^ 2) := by positivity [S.hZ]
    nlinarith
  -- Let `R(z) = (|J0 z| * √(greenNormSq d_sp κ)) / (√(8 Z²) * uNorm z)`. Show `R(z) → 1` as `z ↑ 2m`!
  let R : ℝ → ℝ := fun z =>
    |S.J0 z| * Real.sqrt (greenNormSq d_sp (relKappa S.m z)) / (Real.sqrt (8 * S.Z ^ 2) * S.uNorm z)
  have hR_lim : Tendsto R (𝓝[<] (2 * S.m)) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    -- Choose `ρ ≥ 1` so large that `√(ε_fun ρ) < η / 12` AND `C_far1 / (ρ * √(2 D.N0)) < η / 12`!
    let δ0 : ℝ := min (1 / 4) (η / 12)
    have hδ0 : 0 < δ0 := lt_min (by norm_num) (by linarith)
    have hρ_ev1 : ∀ᶠ (ρ : ℝ) in atTop, ε_fun ρ < δ0 ^ 2 / 4 :=
      hε_lim.eventually (gt_mem_nhds (by positivity))
    have hρ_ev2 : ∀ᶠ (ρ : ℝ) in atTop, S.C_far1 * ρ⁻¹ / Real.sqrt (2 * D.N0) < δ0 := by
      have h1 : Tendsto (fun ρ : ℝ => S.C_far1 * ρ⁻¹ / Real.sqrt (2 * D.N0)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.const_mul S.C_far1).div_const (Real.sqrt (2 * D.N0))
      exact h1.eventually (gt_mem_nhds hδ0)
    rcases ((hρ_ev1.and hρ_ev2).and (eventually_ge_atTop (1 : ℝ))).exists with ⟨ρ, ⟨hερ, hfarρ⟩, hρ1⟩
    -- Now for this fixed `ρ`, gather all `z ↑ 2m` events:
    have hloose_z := hL_top.eventually (hloose_sq ρ hρ1 (δ0 ^ 2 / 4) (by positivity))
    have hnorm_z := (S.hloose_norm hu_blow).eventually (Metric.ball_mem_nhds (1 : ℝ) (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδ0))
    have hfib_z := (S.hloose_fiber hu_blow ρ hρ1).eventually (Metric.ball_mem_nhds (0 : ℝ) hδ0)
    have hu_big := hu_blow.eventually (eventually_gt_atTop (max 1 (S.C_far / (δ0 * Real.sqrt (2 * D.N0)))))
    have hg_rat := (lem_7_4a_gFar_ratio S ρ hρ1).eventually (Metric.ball_mem_nhds (1 : ℝ) hδ0)
    have hz_in := Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)
    filter_upwards [hloose_z, hnorm_z, hfib_z, hu_big, hg_rat, hz_in]
      with z hls hwn hfb hub hgr ⟨hzlo, hzhi⟩
    have hu_pos : 0 < S.uNorm z := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hub.le)
    have h2N0_pos : 0 < Real.sqrt (2 * D.N0) := Real.sqrt_pos.mpr (by linarith)
    -- Step 1: `| (1 / (2 D.N0)) * (vFar z ρ / uNorm z)² - 1 | ≤ 4 δ0`, hence `|vFar z ρ / (√(2 D.N0) * uNorm z) - 1| ≤ 4 δ0`!
    rw [Real.dist_eq, abs_lt] at hwn hfb hgr
    have hwn_le2 : ‖D.w (1 / relKappa S.m z)‖ ≤ 2 := by
      have hsq : ‖D.w (1 / relKappa S.m z)‖ ^ 2 < 2 := by linarith [min_le_left (1 / 2 : ℝ) δ0]
      nlinarith [norm_nonneg (D.w (1 / relKappa S.m z))]
    have hdiff_norm : ‖D.w (1 / relKappa S.m z) - D.Vu ρ (1 / relKappa S.m z)‖ ≤ δ0 := by
      have hsq : ‖D.w (1 / relKappa S.m z) - D.Vu ρ (1 / relKappa S.m z)‖ ^ 2 ≤ δ0 ^ 2 := by
        nlinarith [sq_nonneg δ0]
      nlinarith [norm_nonneg (D.w (1 / relKappa S.m z) - D.Vu ρ (1 / relKappa S.m z))]
    have hrem_ip :
        |(inner ℂ (D.w (1 / relKappa S.m z))
          (D.w (1 / relKappa S.m z) - D.Vu ρ (1 / relKappa S.m z))).re| ≤ 2 * δ0 := by
      have hcs := le_trans (Complex.abs_re_le_norm _)
        (norm_inner_le_norm (𝕜 := ℂ) (D.w (1 / relKappa S.m z))
          (D.w (1 / relKappa S.m z) - D.Vu ρ (1 / relKappa S.m z)))
      exact le_trans hcs (mul_le_mul hwn_le2 hdiff_norm (norm_nonneg _) (by norm_num))
    have hsplit_ip :
        ‖D.w (1 / relKappa S.m z)‖ ^ 2 -
          (inner ℂ (D.w (1 / relKappa S.m z)) (D.Vu ρ (1 / relKappa S.m z))).re =
        (inner ℂ (D.w (1 / relKappa S.m z))
          (D.w (1 / relKappa S.m z) - D.Vu ρ (1 / relKappa S.m z))).re := by
      rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K]
      norm_cast
    set X : ℝ := S.vFar z ρ / (Real.sqrt (2 * D.N0) * S.uNorm z)
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity [S.hvFar_nonneg z ρ]
    have hX_sq : X ^ 2 = (1 / (2 * D.N0)) * (S.vFar z ρ / S.uNorm z) ^ 2 := by
      dsimp [X]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hX2_close : |X ^ 2 - 1| ≤ 4 * δ0 := by
      rw [hX_sq]
      have h1 := abs_le.mp hrem_ip
      have h2 : |‖D.w (1 / relKappa S.m z)‖ ^ 2 - 1| < δ0 := by
        rw [abs_lt]; constructor <;> linarith [min_le_right (1 / 2 : ℝ) δ0]
      rw [abs_lt] at h2
      rw [sub_zero] at hfb
      dsimp [D, SharpLimitInputs.uNorm, SharpLimitInputs.uVec] at hfb h1 h2 hsplit_ip ⊢
      rw [abs_le]
      constructor <;> linarith
    have hX_close : |X - 1| ≤ 4 * δ0 := by
      have hfac : |X ^ 2 - 1| = |X - 1| * (X + 1) := by
        rw [show X ^ 2 - 1 = (X - 1) * (X + 1) by ring, abs_mul, abs_of_pos (show 0 < X + 1 by linarith)]
      rw [hfac] at hX2_close
      nlinarith [abs_nonneg (X - 1)]
    -- Step 2: Compare `X` with `Y := R z * (gFar z ρ / √(greenNormSq d_sp κ))` via `hfar_est`!
    set Y : ℝ := (1 / Real.sqrt (2 * D.N0)) *
      ((Real.exp (-2 * S.t0 * S.m) / (4 * S.m)) * |S.J0 z| * S.gFar z ρ) / S.uNorm z
    have hY_eq : Y = R z * (S.gFar z ρ / Real.sqrt (greenNormSq d_sp (relKappa S.m z))) := by
      dsimp [Y, R]
      have hgn_pos : 0 < Real.sqrt (greenNormSq d_sp (relKappa S.m z)) := by
        have hκp : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm, S.hr_s_lt])
        apply Real.sqrt_pos.mpr
        unfold greenNormSq
        split_ifs <;> positivity [Real.pi_pos]
      have hrew : (1 / Real.sqrt (2 * D.N0)) * (Real.exp (-2 * S.t0 * S.m) / (4 * S.m)) =
          1 / Real.sqrt (8 * S.Z ^ 2) := hconst_id
      calc
        Y = ((1 / Real.sqrt (2 * D.N0)) * (Real.exp (-2 * S.t0 * S.m) / (4 * S.m))) *
              (|S.J0 z| * S.gFar z ρ / S.uNorm z) := by dsimp [Y]; ring
        _ = (1 / Real.sqrt (8 * S.Z ^ 2)) * (|S.J0 z| * S.gFar z ρ / S.uNorm z) := by rw [hrew]
        _ = (|S.J0 z| * Real.sqrt (greenNormSq d_sp (relKappa S.m z)) /
              (Real.sqrt (8 * S.Z ^ 2) * S.uNorm z)) *
            (S.gFar z ρ / Real.sqrt (greenNormSq d_sp (relKappa S.m z))) := by
          field_simp [hgn_pos.ne', hu_pos.ne', (Real.sqrt_pos.mpr (by positivity [S.hZ] : 0 < 8 * S.Z ^ 2)).ne']
    have hXY : |X - Y| ≤ 2 * δ0 := by
      have hfe := S.hfar_est z ρ hzlo hzhi hρ1
      have hrew : X - Y = (S.vFar z ρ - (Real.exp (-2 * S.t0 * S.m) / (4 * S.m)) * |S.J0 z| * S.gFar z ρ) /
          (Real.sqrt (2 * D.N0) * S.uNorm z) := by
        dsimp [X, Y]; field_simp [h2N0_pos.ne', hu_pos.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos h2N0_pos hu_pos), div_le_iff₀ (mul_pos h2N0_pos hu_pos)]
      have hc1 : S.C_far ≤ δ0 * (Real.sqrt (2 * D.N0) * S.uNorm z) := by
        have h1 : S.C_far / (δ0 * Real.sqrt (2 * D.N0)) < S.uNorm z :=
          lt_of_le_of_lt (le_max_right _ _) hub
        have h2 := (div_lt_iff₀ (mul_pos hδ0 h2N0_pos)).mp h1
        linarith
      have hc2 : S.C_far1 * ρ⁻¹ * S.uNorm z ≤ δ0 * (Real.sqrt (2 * D.N0) * S.uNorm z) := by
        have h1 := (div_lt_iff₀ h2N0_pos).mp hfarρ
        nlinarith [hu_pos]
      dsimp [SharpLimitInputs.uNorm, SharpLimitInputs.uVec] at hc1 hc2 ⊢
      linarith
    -- Step 3: `|Y - 1| ≤ 6 δ0` and `|gRat - 1| < δ0` (`δ0 ≤ 1/4`) imply `|R z - 1| < η`!
    have hY_close : |Y - 1| ≤ 6 * δ0 := by
      have h1 : Y - 1 = (X - 1) - (X - Y) := by ring
      rw [h1]
      exact le_trans (abs_sub _ _) (by linarith)
    set G := S.gFar z ρ / Real.sqrt (greenNormSq d_sp (relKappa S.m z))
    have hG_ge : 3 / 4 < G := by linarith [min_le_left (1 / 4 : ℝ) (η / 12)]
    have hG_pos : 0 < G := by linarith
    have hR_close : |R z - 1| ≤ 10 * δ0 := by
      have h1 : (R z - 1) * G = (Y - 1) - (G - 1) := by rw [hY_eq]; ring
      have h2 : |R z - 1| * G ≤ 7 * δ0 := by
        rw [← abs_of_pos hG_pos, ← abs_mul, h1]
        have hGabs : |G - 1| < δ0 := abs_lt.mpr hgr
        exact le_trans (abs_sub _ _) (by linarith)
      nlinarith [abs_nonneg (R z - 1)]
    rw [Real.dist_eq]
    have h10 : 10 * δ0 < η := by
      have : δ0 ≤ η / 12 := min_le_right _ _
      linarith
    linarith
  -- Part 1: `(uNorm z)² / (((J0 z)² / (8 Z²)) * greenNormSq) = (R z ^ 2)⁻¹ → 1`!
  have hnorm_lim : Tendsto
      (fun z : ℝ =>
        (S.uNorm z) ^ 2 / (((S.J0 z) ^ 2 / (8 * S.Z ^ 2)) * greenNormSq d_sp (relKappa S.m z)))
      (𝓝[<] (2 * S.m)) (𝓝 1) := by
    have hinv := (hR_lim.pow 2).inv₀ (by norm_num)
    rw [one_pow, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith [S.hm] : (0 : ℝ) < 2 * S.m)] with z ⟨hz0, hz2⟩
    have hκp : 0 < relKappa S.m z := Real.sqrt_pos.mpr (by nlinarith [S.hm])
    have hgn_nn : 0 ≤ greenNormSq d_sp (relKappa S.m z) := by
      unfold greenNormSq; split_ifs <;> positivity [Real.pi_pos]
    dsimp [R]
    rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hgn_nn, Real.sq_sqrt (by positivity [S.hZ]), inv_div]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  -- Part 2: `deriv J0 z / (uNorm z)² → 1` (from `lem_7_2b_J0_hasDeriv` + `uNorm → ∞`), so multiplying by Part 1 gives the ODE!
  have hderiv_ratio : Tendsto (fun z : ℝ => deriv S.J0 z / (S.uNorm z) ^ 2) (𝓝[<] (2 * S.m)) (𝓝 1) := by
    let C_src : ℝ := S.C_w + 2 * S.m * S.C_w
    have herr_lim : Tendsto (fun z : ℝ => C_src * (1 + S.uNorm z) / (S.uNorm z) ^ 2)
        (𝓝[<] (2 * S.m)) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => C_src * ((S.uNorm z) ^ 2)⁻¹) (𝓝[<] (2 * S.m)) (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hu_blow)).const_mul C_src
      have h2 : Tendsto (fun z : ℝ => C_src * (S.uNorm z)⁻¹) (𝓝[<] (2 * S.m)) (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hu_blow).const_mul C_src
      have hsum : Tendsto (fun z : ℝ => C_src * ((S.uNorm z) ^ 2)⁻¹ + C_src * (S.uNorm z)⁻¹)
          (𝓝[<] (2 * S.m)) (𝓝 0) := by simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [hu_blow.eventually (eventually_gt_atTop (0 : ℝ))] with z huz
      field_simp [huz.ne']
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [herr_lim.eventually (gt_mem_nhds hε),
      hu_blow.eventually (eventually_gt_atTop (0 : ℝ)),
      Ioo_mem_nhdsLT (by linarith [S.hr_s] : 2 * S.m - S.r_s < 2 * S.m)] with z herr huz ⟨hzlo, hzhi⟩
    rcases lem_7_2b_J0_hasDeriv S.toResolventSource hzlo hzhi with ⟨dJ, hdJ, hbound⟩
    have hdJ' : HasDerivAt S.J0 dJ z := hdJ
    rw [hdJ'.deriv, Real.dist_eq]
    have hrew : dJ / (S.uNorm z) ^ 2 - 1 = (dJ - (S.uNorm z) ^ 2) / (S.uNorm z) ^ 2 := by
      field_simp [huz.ne']
    rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos huz)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hbound (sq_nonneg _)) herr
  have hode_lim : Tendsto
      (fun z : ℝ =>
        (deriv S.J0 z / (S.J0 z) ^ 2) / (greenNormSq d_sp (relKappa S.m z) / (8 * S.Z ^ 2)))
      (𝓝[<] (2 * S.m)) (𝓝 1) := by
    have hprod := hderiv_ratio.mul hnorm_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hu_blow.eventually (eventually_gt_atTop (0 : ℝ))] with z huz
    field_simp [huz.ne']
  exact ⟨hnorm_lim, hode_lim⟩

/-- Theorem 7.1(i) (`shp12:main(i)`) & Theorem 1.2 (`thm:slow3`) for 3D `φ⁴` and 3D Ising:
For every `Sys : HardDisk3DSystem H H0` (ZERO extra theorem hypotheses — both positivity on a
threshold neighborhood and a.e. non-vanishing are proved inside Section 6!),
`lim_{κ → 0⁺} log(1/κ) ∫_0^κ (1 - Re s₀(k)) / k dk = π² / 2`! -/
theorem thm_7_1_sharp_3d {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (Sys : HardDisk3DSystem H H0) :
    Tendsto (scat3DMean Sys.slow.s0) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 2)) := by
  -- Step 1: From Section 6 (`lem_6_4_upper_bound_J0` + `lem_6_2b_pos_neighborhood`), derive `J0 → 0`, `-J0 ≥ c κ`, and `r₀`!
  rcases lem_6_2b_pos_neighborhood Sys.slow with ⟨r₀, hr₀, hr₀_le, hpos_r₀⟩
  rcases lem_6_4_upper_bound_J0 Sys.slow with ⟨_, hJ0_lim, hJ0_low⟩
  have hJ0_lim' : Tendsto Sys.sharp.J0 (𝓝[<] (2 * Sys.sharp.m)) (𝓝 0) := by
    simpa [Sys.hm_eq, Sys.hJ0_eq] using hJ0_lim
  have hJ0_low' : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * Sys.sharp.m),
      c * relKappa Sys.sharp.m z ≤ -Sys.sharp.J0 z := by
    simpa [Sys.hm_eq, Sys.hJ0_eq] using hJ0_low
  -- Step 2: From Section 7 (`lem_7_4_threshold_ode`), obtain the exact 2D-space ODE!
  have hODE := (lem_7_4_threshold_ode Sys.sharp hJ0_lim' hJ0_low').2
  let r_ode : ℝ := min Sys.sharp.r_s r₀
  have hr_ode : 0 < r_ode := lt_min Sys.sharp.hr_s hr₀
  have hr_ode_lt : r_ode < Sys.sharp.m := lt_of_le_of_lt (min_le_left _ _) Sys.sharp.hr_s_lt
  have hJ0_neg : ∀ z : ℝ, 2 * Sys.sharp.m - r_ode < z → z < 2 * Sys.sharp.m → Sys.sharp.J0 z < 0 := by
    intro z hz1 hz2
    have hτ0 : 0 < 2 * Sys.slow.m - z := by rw [← Sys.hm_eq]; linarith
    have hτr₀ : 2 * Sys.slow.m - z < r₀ := by
      have : r_ode ≤ r₀ := min_le_right _ _
      rw [← Sys.hm_eq]; linarith
    have hpos := hpos_r₀ (2 * Sys.slow.m - z) hτ0 hτr₀
    have hrew : 2 * Sys.slow.m - (2 * Sys.slow.m - z) = z := by ring
    rw [hrew, ← Sys.hJ0_eq] at hpos
    linarith
  have hJ0_diff : ∀ z : ℝ, 2 * Sys.sharp.m - r_ode < z → z < 2 * Sys.sharp.m →
      DifferentiableAt ℝ Sys.sharp.J0 z := by
    intro z hz1 hz2
    have h1 : 2 * Sys.sharp.m - Sys.sharp.r_s < z := by linarith [min_le_left Sys.sharp.r_s r₀]
    rcases lem_7_2b_J0_hasDeriv Sys.sharp.toResolventSource h1 hz2 with ⟨_, hdJ, _⟩
    exact hdJ.differentiableAt
  -- Step 3: Integrate the ODE (`lem_7_7_ode_integration_2d`) to get `(-1 / J0(2√(m²-κ²))) / log(1/κ) → 1 / (16 π m Z²)`!
  have hODE_int := lem_7_7_ode_integration_2d Sys.sharp.hm Sys.sharp.hZ hr_ode hr_ode_lt hJ0_neg hJ0_diff hODE
  -- Step 4: Convert to `log(1/τ) * (-Sys.slow.J0(2m - τ)) → 32 π m Z²` as `τ → 0⁺`!
  have hκ_of_τ : Tendsto (fun τ : ℝ => relKappa Sys.sharp.m (2 * Sys.sharp.m - τ)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · unfold relKappa
      have hc : Continuous (fun τ : ℝ => Real.sqrt (Sys.sharp.m ^ 2 - (2 * Sys.sharp.m - τ) ^ 2 / 4)) := by fun_prop
      have hv : Real.sqrt (Sys.sharp.m ^ 2 - (2 * Sys.sharp.m - 0) ^ 2 / 4) = 0 := by
        have : Sys.sharp.m ^ 2 - (2 * Sys.sharp.m - 0) ^ 2 / 4 = 0 := by ring
        rw [this, Real.sqrt_zero]
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hv] at h0
    · filter_upwards [Ioo_mem_nhdsGT Sys.sharp.hm] with τ ⟨hτ0, hτm⟩
      exact Real.sqrt_pos.mpr (by nlinarith)
  have hcomp := hODE_int.comp hκ_of_τ
  have hrat := tendsto_log_relKappa_div_log_tau Sys.sharp.hm
  have hprod := hcomp.mul hrat
  have hval_prod : (1 / (16 * Real.pi * Sys.sharp.m * Sys.sharp.Z ^ 2)) * (1 / 2) =
      1 / (32 * Real.pi * Sys.sharp.m * Sys.sharp.Z ^ 2) := by ring
  rw [hval_prod] at hprod
  have hinv := hprod.inv₀ (by positivity [Real.pi_pos, Sys.sharp.hm, Sys.sharp.hZ])
  have hval_inv : (1 / (32 * Real.pi * Sys.sharp.m * Sys.sharp.Z ^ 2))⁻¹ =
      32 * Real.pi * Sys.sharp.m * Sys.sharp.Z ^ 2 := by rw [one_div, inv_inv]
  rw [hval_inv] at hinv
  have hJ0_tau_lim : Tendsto (fun τ : ℝ => Real.log (1 / τ) * (-Sys.slow.J0 (2 * Sys.slow.m - τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (32 * Real.pi * Sys.slow.m * Sys.slow.Z ^ 2)) := by
    rw [← Sys.hm_eq, ← Sys.hZ_eq, ← Sys.hJ0_eq]
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min Sys.sharp.hm (lt_min hr_ode (lt_min zero_lt_one (by positivity [Sys.sharp.hm] : (0 : ℝ) < 1 / (2 * Sys.sharp.m)))))] with τ ⟨hτ0, hτmin⟩
    have hτm : τ < Sys.sharp.m := lt_of_lt_of_le hτmin (min_le_left _ _)
    have hτr : τ < r_ode := lt_of_lt_of_le hτmin (le_trans (min_le_right _ _) (min_le_left _ _))
    have hτ1 : τ < 1 := lt_of_lt_of_le hτmin (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hτ2m : τ < 1 / (2 * Sys.sharp.m) := lt_of_lt_of_le hτmin (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hlogτ : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
    have hκsq : (relKappa Sys.sharp.m (2 * Sys.sharp.m - τ)) ^ 2 =
        Sys.sharp.m ^ 2 - (2 * Sys.sharp.m - τ) ^ 2 / 4 := by
      unfold relKappa; exact Real.sq_sqrt (by nlinarith)
    have hz_back : 2 * Real.sqrt (Sys.sharp.m ^ 2 - (relKappa Sys.sharp.m (2 * Sys.sharp.m - τ)) ^ 2) =
        2 * Sys.sharp.m - τ := by
      rw [hκsq]
      have : Sys.sharp.m ^ 2 - (Sys.sharp.m ^ 2 - (2 * Sys.sharp.m - τ) ^ 2 / 4) =
          ((2 * Sys.sharp.m - τ) / 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]; ring
    have hκp : 0 < relKappa Sys.sharp.m (2 * Sys.sharp.m - τ) := Real.sqrt_pos.mpr (by nlinarith)
    have hκlt1 : relKappa Sys.sharp.m (2 * Sys.sharp.m - τ) < 1 ∨
        1 ≤ relKappa Sys.sharp.m (2 * Sys.sharp.m - τ) := lt_or_ge _ _
    have hJneg : Sys.sharp.J0 (2 * Sys.sharp.m - τ) < 0 := hJ0_neg (2 * Sys.sharp.m - τ) (by linarith) (by linarith)
    simp only [Function.comp_def, hz_back]
    have hκ1 : relKappa Sys.sharp.m (2 * Sys.sharp.m - τ) < 1 := by
      unfold relKappa; rw [Real.sqrt_lt' zero_lt_one]
      have := (lt_div_iff₀ (by positivity [Sys.sharp.hm] : 0 < 2 * Sys.sharp.m)).mp hτ2m
      nlinarith
    have hlogκ_ne : Real.log (1 / relKappa Sys.sharp.m (2 * Sys.sharp.m - τ)) ≠ 0 :=
      (Real.log_pos (one_lt_one_div hκp hκ1)).ne'
    field_simp [hlogτ.ne', hlogκ_ne, hJneg.ne]
  -- Step 5: Apply Section 6's exact Tauberian bridge (`thm_6_8_exact_limit_from_J0`)!
  exact thm_6_8_exact_limit_from_J0 Sys.slow hJ0_tau_lim

/-- Theorem 7.1(ii) (`shp12:main(ii)`) & Theorem 1.3 (`thm:linel`) for 2D `φ⁴`:
For every `Sys : TwoDimFullSystem H H0`,
`lim_{ε → 0⁺} (1 / ε) ∫_0^ε ‖s(k) + 1‖² dk = 0`! -/
theorem thm_7_1_sharp_2d {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (Sys : TwoDimFullSystem H H0) :
    Tendsto (scat2DMean Sys.twod.s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Step 1: Derive `J0 → 0` (`lem_5_3_J0_tendsto_zero_2d`) and `-J0 ≥ c κ` (`lem_5_2_strict_S_bound`) from Section 5!
  have hJ0_lim : Tendsto Sys.sharp.J0 (𝓝[<] (2 * Sys.sharp.m)) (𝓝 0) := by
    simpa [Sys.hm_eq, Sys.hJ0_eq] using lem_5_3_J0_tendsto_zero_2d Sys.twod
  have hJ0_low : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * Sys.sharp.m),
      c * relKappa Sys.sharp.m z ≤ -Sys.sharp.J0 z := by
    rcases lem_5_2_strict_S_bound Sys.twod with ⟨_, δ, _, hδ, _, hS⟩
    refine ⟨2 * Sys.twod.Z ^ 2 * Sys.twod.m, by positivity [Sys.twod.hZ, Sys.twod.hm], ?_⟩
    rw [Sys.hm_eq, Sys.hJ0_eq]
    have hκ0 : Tendsto (fun z : ℝ => relKappa Sys.twod.m z) (𝓝[<] (2 * Sys.twod.m)) (𝓝 0) := by
      unfold relKappa
      have hc : Continuous (fun z : ℝ => Real.sqrt (Sys.twod.m ^ 2 - z ^ 2 / 4)) := by fun_prop
      have hv : Real.sqrt (Sys.twod.m ^ 2 - (2 * Sys.twod.m) ^ 2 / 4) = 0 := by
        have : Sys.twod.m ^ 2 - (2 * Sys.twod.m) ^ 2 / 4 = 0 := by ring
        rw [this, Real.sqrt_zero]
      simpa [hv] using (hc.tendsto (2 * Sys.twod.m)).mono_left nhdsWithin_le_nhds
    filter_upwards [hκ0.eventually (gt_mem_nhds hδ), Ioo_mem_nhdsLT (by linarith [Sys.twod.hm] : (0 : ℝ) < 2 * Sys.twod.m)]
      with z hκδ ⟨hz0, hz2⟩
    have hκp : 0 < relKappa Sys.twod.m z := Real.sqrt_pos.mpr (by nlinarith [Sys.twod.hm])
    have hz_eq : 2 * Real.sqrt (Sys.twod.m ^ 2 - (relKappa Sys.twod.m z) ^ 2) = z := by
      unfold relKappa; rw [Real.sq_sqrt (by nlinarith [Sys.twod.hm])]
      have : Sys.twod.m ^ 2 - (Sys.twod.m ^ 2 - z ^ 2 / 4) = (z / 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]; ring
    have hlow := (hS (relKappa Sys.twod.m z) hκp hκδ).2
    rwa [hz_eq] at hlow
  -- Step 2: Obtain the exact 1D-space ODE from `lem_7_4_threshold_ode`!
  have hODE := (lem_7_4_threshold_ode Sys.sharp hJ0_lim hJ0_low).2
  -- Step 3: Integrate the 1D ODE (`lem_7_7_ode_integration_1d`) on `(2m - min r_s δ₀, 2m)`!
  let r_ode : ℝ := min Sys.sharp.r_s Sys.twod.δ₀
  have hr_ode : 0 < r_ode := lt_min Sys.sharp.hr_s Sys.twod.hδ₀
  have hr_ode_lt : r_ode < Sys.sharp.m := lt_of_le_of_lt (min_le_left _ _) Sys.sharp.hr_s_lt
  have hJ0_neg : ∀ z : ℝ, 2 * Sys.sharp.m - r_ode < z → z < 2 * Sys.sharp.m → Sys.sharp.J0 z < 0 := by
    intro z hz1 hz2
    have hz_δ0 : 2 * Sys.twod.m - Sys.twod.δ₀ < z := by
      have : r_ode ≤ Sys.twod.δ₀ := min_le_right _ _
      rw [← Sys.hm_eq]; linarith
    rw [Sys.hJ0_eq]
    rcases Sys.twod.hstrict_2d z hz_δ0 (by rwa [← Sys.hm_eq]) with ⟨hden, hle⟩
    have hneg : -(2 * Sys.twod.Z ^ 4) / (2 * Sys.twod.B2D z + Sys.twod.C_rest + 2 / (3 * Sys.twod.lam)) < 0 :=
      div_neg_of_neg_of_pos (by have := pow_pos Sys.twod.hZ 4; linarith) hden
    linarith
  have hJ0_diff : ∀ z : ℝ, 2 * Sys.sharp.m - r_ode < z → z < 2 * Sys.sharp.m →
      DifferentiableAt ℝ Sys.sharp.J0 z := by
    intro z hz1 hz2
    have h1 : 2 * Sys.sharp.m - Sys.sharp.r_s < z := by linarith [min_le_left Sys.sharp.r_s Sys.twod.δ₀]
    rcases lem_7_2b_J0_hasDeriv Sys.sharp.toResolventSource h1 hz2 with ⟨_, hdJ, _⟩
    exact hdJ.differentiableAt
  have hODE_int := lem_7_7_ode_integration_1d Sys.sharp.hm Sys.sharp.hZ hr_ode hr_ode_lt hJ0_neg hJ0_diff hODE
  -- Step 4: Deduce `S(iκ) = 1 + J0(z) / (4 Z² κ z) → 1 - 2 = -1`, hence `poissonMean2D → -1`!
  have hS_lim : Tendsto
      (fun κ : ℝ =>
        1 + Sys.twod.J0 (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2)) /
          (4 * Sys.twod.Z ^ 2 * κ * (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    have hinv := hODE_int.inv₀ (by positivity [Sys.sharp.hm, Sys.sharp.hZ])
    have hval_inv : (1 / (16 * Sys.sharp.m * Sys.sharp.Z ^ 2))⁻¹ =
        16 * Sys.sharp.m * Sys.sharp.Z ^ 2 := by rw [one_div, inv_inv]
    rw [hval_inv] at hinv
    have hden_lim : Tendsto (fun κ : ℝ => 4 * Sys.twod.Z ^ 2 * (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 (8 * Sys.twod.Z ^ 2 * Sys.twod.m)) := by
      have hc : Continuous (fun κ : ℝ => 4 * Sys.twod.Z ^ 2 * (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2))) := by fun_prop
      have hv : 4 * Sys.twod.Z ^ 2 * (2 * Real.sqrt (Sys.twod.m ^ 2 - (0 : ℝ) ^ 2)) =
          8 * Sys.twod.Z ^ 2 * Sys.twod.m := by
        rw [zero_pow (by decide), sub_zero, Real.sqrt_sq Sys.twod.hm.le]; ring
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hv] at h0
    have hneg_div : Tendsto
        (fun κ : ℝ => -(κ * -(1 / Sys.sharp.J0 (2 * Real.sqrt (Sys.sharp.m ^ 2 - κ ^ 2))))⁻¹ /
          (4 * Sys.twod.Z ^ 2 * (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 (-2)) := by
      have h1 := hinv.neg.div hden_lim (by positivity [Sys.twod.hZ, Sys.twod.hm])
      have hv : -(16 * Sys.sharp.m * Sys.sharp.Z ^ 2) / (8 * Sys.twod.Z ^ 2 * Sys.twod.m) = -2 := by
        rw [Sys.hm_eq, Sys.hZ_eq]; field_simp [Sys.twod.hm.ne', Sys.twod.hZ.ne']; ring
      rwa [hv] at h1
    have hadd1 : Tendsto
        (fun κ : ℝ => (1 : ℝ) + -(κ * -(1 / Sys.sharp.J0 (2 * Real.sqrt (Sys.sharp.m ^ 2 - κ ^ 2))))⁻¹ /
          (4 * Sys.twod.Z ^ 2 * (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hneg_div
      have hval : (1 : ℝ) + (-2) = -1 := by norm_num
      rwa [hval] at h1
    refine hadd1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Sys.twod.hm] with κ ⟨hκ0, hκm⟩
    rw [Sys.hm_eq, Sys.hJ0_eq]
    have hsq_pos : 0 < Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    field_simp [hκ0.ne', Sys.twod.hZ.ne', hsq_pos.ne']
  have hpm_lim : Tendsto (fun κ : ℝ => poissonMean2D Sys.twod.s Sys.twod.δ₁ κ) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hS_ev := (Metric.tendsto_nhds.mp hS_lim) (ε / 2) (by linarith)
    have hC_ev : ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ), Sys.twod.C_P * κ < ε / 2 := by
      have h1 : Tendsto (fun κ : ℝ => Sys.twod.C_P * κ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul Sys.twod.C_P
      exact h1.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hS_ev, hC_ev, Ioo_mem_nhdsGT Sys.twod.hδ₁] with κ hSκ hCκ ⟨hκ0, hκδ1⟩
    have hP := lem_5_1_poisson_2d Sys.twod hκ0 hκδ1
    rw [Real.dist_eq] at hSκ ⊢
    have htri := abs_sub_le (poissonMean2D Sys.twod.s Sys.twod.δ₁ κ)
      (1 + Sys.twod.J0 (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2)) /
        (4 * Sys.twod.Z ^ 2 * κ * (2 * Real.sqrt (Sys.twod.m ^ 2 - κ ^ 2)))) (-1)
    linarith
  -- Step 5: Apply `thm_7_1_poisson_to_L2_2d`!
  exact thm_7_1_poisson_to_L2_2d Sys.twod.hδ₁ Sys.twod.hs_meas Sys.twod.hs_le_one hpm_lim

/-- Corollary 7.7 (`shp12:ising`, 3D Ising scaling limit):
The 3D Ising scaling limit satisfies `HardDisk3DSystem H H0` with `c_lam = 0`, so `thm_7_1_sharp_3d`
yields the identical universal hard-disk limit `π² / 2`! -/
theorem cor_7_7_ising_3d {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (Sys : HardDisk3DSystem H H0)
    (_hising : Sys.slow.c_lam = 0) :
    Tendsto (scat3DMean Sys.slow.s0) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 2)) :=
  thm_7_1_sharp_3d Sys

end HardDiskScattering.Proofs
