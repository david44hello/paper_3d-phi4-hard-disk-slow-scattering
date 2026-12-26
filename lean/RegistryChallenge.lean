-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace HardDiskScattering

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## 1. Elementary Geometric, Kinematic, and Analytic Definitions -/

/-- Two-dimensional spatial momentum/position vector `ℝ²`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean spacetime vector `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Pairwise Euclidean diameter of a four-point configuration in `ℝᵈ`. -/
noncomputable def diam4 {d : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin d)) : ℝ :=
  max
    (max (max ‖x 0 - x 1‖ ‖x 0 - x 2‖) (max ‖x 0 - x 3‖ ‖x 1 - x 2‖))
    (max ‖x 1 - x 3‖ ‖x 2 - x 3‖)

/-- `IsProjOrder x u t` asserts that `u` is a unit vector and `t 0 ≤ t 1 ≤ t 2 ≤ t 3`
are the sorted projections `⟪u, x i⟫` of the four points `x` onto the line spanned by `u`. -/
def IsProjOrder {d : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t : Fin 4 → ℝ) : Prop :=
  ‖u‖ = 1 ∧
  t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧
  ∃ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4, t i = inner ℝ u (x (σ i))

/-- Embed three points `(y₀, y₁, y₂)` into the four-point configuration `(y₀, y₁, y₂, 0)` in `ℝ³`. -/
def embed3to4 (y : Fin 3 → Vec3) : Fin 4 → Vec3 :=
  ![y 0, y 1, y 2, 0]

/-- Below-threshold 3D four-point Laplace transform
`L_q f = ∫_{(ℝ³)³} f(x₁, x₂, x₃, 0) exp(q₁·x₁ + q₂·x₂ + q₃·x₃) dx₁ dx₂ dx₃`. -/
noncomputable def laplace4_3D (f : (Fin 4 → Vec3) → ℝ) (q : Fin 4 → Vec3) : ℝ :=
  ∫ y : Fin 3 → Vec3, f (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (q i.castSucc) (y i))


/-- Below-threshold Euclidean relative momentum `κ(m, z) = √(m² - z²/4)` for `0 < z < 2m`. -/
noncomputable def relKappa (m z : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 - z ^ 2 / 4)

/-- Two-particle invariant mass `M(m, k) = 2 √(m² + k²)` as a function of scalar relative momentum `k`. -/
noncomputable def massFromK (m k : ℝ) : ℝ :=
  2 * Real.sqrt (m ^ 2 + k ^ 2)


/-- Exact 3D Yukawa bubble integral `∫_{ℝ³} exp(z x₀ - 2 m ‖x‖) / ‖x‖² dx`. -/
noncomputable def yukawaBubble3D (m z : ℝ) : ℝ :=
  ∫ x : Vec3, Real.exp (z * x 0 - 2 * m * ‖x‖) / ‖x‖ ^ 2

/-- Exact 2D parameter integral `(1 / (4 π)) ∫_0^1 (m² - t (1 - t) z²)⁻¹ dt`
(used in `hB2D_asymp` for the Section 5.3 step-5 bubble bound). -/
noncomputable def bubble2DExact (m z : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ t in Set.Ioo (0 : ℝ) 1, (m ^ 2 - t * (1 - t) * z ^ 2)⁻¹

/-- Logarithmically weighted s-wave scattering mean in 3D:
`log(1/κ) * ∫_0^κ (1 - Re s₀(k)) / k dk`. -/
noncomputable def scat3DMean (s0 : ℝ → ℂ) (κ : ℝ) : ℝ :=
  Real.log (1 / κ) * ∫ k in Set.Ioo (0 : ℝ) κ, (1 - (s0 k).re) / k


/-- Threshold Poisson mean of `Re s(k)` in 2D: `(2κ/π) * ∫_0^δ Re(s(k)) / (k² + κ²) dk`. -/
noncomputable def poissonMean2D (s : ℝ → ℂ) (δ κ : ℝ) : ℝ :=
  (2 * κ / Real.pi) * ∫ k in Set.Ioo (0 : ℝ) δ, (s k).re / (k ^ 2 + κ ^ 2)

/-- The four imaginary momenta `q₁, q₂, q₃, q₄ ∈ ℝ³` of Eq. (4.1) for energy `z ∈ (0, 2m)`
and spatial unit direction `e ∈ ℝ²`: `q₁ = (-z/2, -κ e)`, `q₂ = (-z/2, κ e)`, `q₃ = -q₁`, `q₄ = -q₂`. -/
noncomputable def scatMomenta3D (m z : ℝ) (e : Vec2) : Fin 4 → Vec3 :=
  let κ := relKappa m z
  fun i =>
    WithLp.toLp 2 (match i with
      | 0 => ![-(z / 2), -(κ * e 0), -(κ * e 1)]
      | 1 => ![-(z / 2),   κ * e 0,    κ * e 1]
      | 2 => ![  z / 2,    κ * e 0,    κ * e 1]
      | 3 => ![  z / 2,  -(κ * e 0), -(κ * e 1)])


/-! ## 2. Typed Input Structures for the Four Compared Theorems -/

/-- Inputs for Proposition 4.1 (`scat12:strict`):
any measurable function `U_j` satisfying the Proposition 2.3 product-gap bound `hUj_gap`
(proved in Section 2, assumed here), together with the regularized integration-by-parts identity
`hibp` (from the proof of Proposition 4.1), `[PartK]` Prop II.6.3(ii) (`hPartK_strict`, with
`c_lam ≥ 0`), and `r ↑ 1` normalization limits (`hsmear_lim`, `hpole_lim`, `hB_lim`).
Compactness geometric margin, 9D Bochner `Integrable` absolute convergence of `laplace4_3D U_j`,
and the `r ↑ 1` dominated-convergence limit are proved in Lean. -/
structure StrictSignInputs where
  m : ℝ
  hm : 0 < m
  mBar : ℝ
  hmBar_lo : 2 * m < mBar
  hmBar_hi : mBar < 3 * m
  Z : ℝ
  hZ : 0 < Z
  /-- Contact term `c_lam ≥ 0` (`2 / (3 λ)` for `φ⁴`, `0` for 3D Ising). -/
  c_lam : ℝ
  hc_lam : 0 ≤ c_lam
  /-- The amputated 4-point cumulant `U_j : (Fin 4 → Vec3) → ℝ` satisfying the Proposition 2.3
  product-gap bound (`prop_2_3_gap`). -/
  U_j : (Fin 4 → Vec3) → ℝ
  hUj_meas : AEStronglyMeasurable (fun y : Fin 3 → Vec3 => U_j (embed3to4 y)) volume
  C_gap : ℝ
  hC_gap : 0 ≤ C_gap
  hUj_gap : ∀ (x : Fin 4 → Vec3) (u : Vec3) (t : Fin 4 → ℝ),
    IsProjOrder x u t →
    |U_j x| ≤ C_gap * (1 + diam4 x) ^ 2 *
      Real.exp (-(mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * m * (t 2 - t 1)))
  /-- Bubble sum `B(z, e) > 0` for `0 < z < 2m` and unit `e`. -/
  B : ℝ → Vec2 → ℝ
  hB_pos : ∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * m → ‖e‖ = 1 → 0 < B z e
  /-- Regularized `r < 1` raw cumulant Laplace transform `L_{rq} D` and bubble `B_reg`. -/
  LqD_reg : ℝ → ℝ → Vec2 → ℝ
  B_reg : ℝ → ℝ → Vec2 → ℝ
  /-- Single-point smearing factor `Q(-r² m²) ∫ e^{r q_i·x} b(x) dx`
  and pair-function pole residue factor `(m² - r² m²) ∫ e^{r q_i·x} G(x) dx`. -/
  smearFactor : ℝ → ℝ
  poleFactor : ℝ → ℝ
  /-- Standard convolution / integration-by-parts identity for `0 < r < 1` on compactly supported
  smooth `b` (`U_j = (-2) * (((-Δ + m²) Q(-Δ) b)^{*4} * D)` with `L_{rq} D` absolutely convergent
  by `[PartK]` Prop II.6.3(i)). -/
  hibp : ∀ (z : ℝ) (e : Vec2) (r : ℝ), 0 < z → z < 2 * m → ‖e‖ = 1 → 0 < r → r < 1 →
    -(1 / 2 : ℝ) * laplace4_3D U_j (fun i => r • scatMomenta3D m z e i) =
      LqD_reg r z e * (smearFactor r) ^ 4 * (m ^ 2 - r ^ 2 * m ^ 2) ^ 4
  /-- Published `[PartK]` Prop II.6.3(ii) (and `[Goel223]` Prop 4.2 for Ising):
  strict fourth-cumulant lower bound at `0 < r < 1`. -/
  hPartK_strict : ∀ (z : ℝ) (e : Vec2) (r : ℝ), 0 < z → z < 2 * m → ‖e‖ = 1 → 0 < r → r < 1 →
    0 < B_reg r z e + c_lam ∧
    (poleFactor r) ^ 4 / ((m ^ 2 - r ^ 2 * m ^ 2) ^ 4 * (B_reg r z e + c_lam)) ≤ LqD_reg r z e
  /-- Normalization limits as `r ↑ 1` (from Eq. (2.1) and `[PartK]` Thm II.5.1(iii)). -/
  hsmear_lim : Tendsto smearFactor (𝓝[<] (1 : ℝ)) (𝓝 1)
  hpole_lim : Tendsto poleFactor (𝓝[<] (1 : ℝ)) (𝓝 Z)
  hB_lim : ∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * m → ‖e‖ = 1 →
    Tendsto (fun r : ℝ => B_reg r z e) (𝓝[<] (1 : ℝ)) (𝓝 (B z e))


/-- Inputs for Section 5 (2D `φ⁴` scattering Theorem 5.1 and threshold bound Theorem 5.2):
encodes `|s(k)| ≤ 1`, the paper's 2D Proposition 4.1 strict bound with the step-5 splitting of
`𝓑(q)` (`hstrict_2d`), the step-5 2D bubble estimate derived from `[PartK]` Eq. (II.7.2)
(`hB2D_asymp`), the Theorem 5.1 vanishing reduction in 1+1D (`hGoel223_2d_vanish`, unused in
the proof of Theorem 5.2), and Eq. (5.7) before folding (`hPoisson_halfdisk_2d`, incorporating
steps 1–4 of Section 5.3: analyticity, Eqs. (5.3)–(5.4), Eq. (5.6), and the half-disk Poisson
integral). -/
structure TwoDimInputs where
  m : ℝ
  hm : 0 < m
  Z : ℝ
  hZ : 0 < Z
  lam : ℝ
  hlam : 0 < lam
  /-- Measurable 2D two-particle phase `s(k)` (`k > 0`, `M = 2√(m²+k²)`), with `|s(k)| ≤ 1` a.e.
  (`[PartFour]` completeness + Poincaré intertwining, Eq. (5.1)). -/
  s : ℝ → ℂ
  hs_meas : AEStronglyMeasurable s volume
  hs_le_one : ∀ᵐ k : ℝ ∂volume, 0 < k → ‖s k‖ ≤ 1
  /-- Below-threshold amplitude `J_0(z)` and 2D bubble `B_2D(z)` (arbitrary real functions). -/
  J0 : ℝ → ℝ
  B2D : ℝ → ℝ
  /-- Threshold neighborhood radius `δ₀ ∈ (0, m)` where `B(q₁ - q₂)` stays bounded
  (matching TeX Section 5.3; avoids the `z → 0` region where `𝔍(z) → 0`). -/
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  hδ₀_lt : δ₀ < m
  /-- Paper's own 2D Proposition 4.1 strict bound with the Section 5.3 step-5 splitting of `𝓑(q)`
  (derived from `[PartK]` Prop II.6.3 in 2D) on `(2m - δ₀, 2m)`:
  `J_0(z) ≤ -2 Z⁴ / (2 B_2D(z) + C_rest + 2/(3λ))`. -/
  C_rest : ℝ
  hC_rest : 0 ≤ C_rest
  hB2D_nonneg : ∀ z : ℝ, 2 * m - δ₀ < z → z < 2 * m → 0 ≤ B2D z
  hstrict_2d : ∀ z : ℝ, 2 * m - δ₀ < z → z < 2 * m →
    0 < 2 * B2D z + C_rest + 2 / (3 * lam) ∧
    J0 z ≤ -(2 * Z ^ 4) / (2 * B2D z + C_rest + 2 / (3 * lam))
  /-- Paper's Section 5.3 step-5 2D bubble estimate derived from `[PartK]` Eq. (II.7.2)
  on `(2m - δ₀, 2m)`: `B_2D(z) ≤ Z² * bubble2DExact m z + C_B`.
  (The exact evaluation `bubble2DExact m z = (1 / (2 π z κ)) arctan(z / (2 κ))` is proved
  unconditionally in `Integrals.lean`.) -/
  C_B : ℝ
  hC_B : 0 ≤ C_B
  hB2D_asymp : ∀ z : ℝ, 2 * m - δ₀ < z → z < 2 * m →
    B2D z ≤ Z ^ 2 * bubble2DExact m z + C_B
  /-- Reduction step of the paper's Theorem 5.1 (Section 5.2, adapting `[Goel223]` to 1+1D;
  required by `TwoDimInputs` though not used in the proof of Theorem 5.2): if `s(k) = 1` a.e.
  on `(0, ε)` for some `ε > 0`, then `J_0(z) = 0` for some `z ∈ (2m - δ₀, 2m)`. -/
  hGoel223_2d_vanish : ∀ ε : ℝ, 0 < ε →
    (∀ᵐ k : ℝ ∂volume, k ∈ Set.Ioo (0 : ℝ) ε → s k = 1) →
    ∃ z : ℝ, 2 * m - δ₀ < z ∧ z < 2 * m ∧ J0 z = 0
  /-- Paper's Eq. (5.7) before even-symmetry folding (incorporating Section 5.3 steps 1–4:
  analyticity at total momentum zero, boost formula (5.3), phase formula (5.4), bound (5.6),
  and the classical half-disk Poisson integral). Even-symmetry folding to `poissonMean2D` is
  proved in `Sec5TwoDim.lean`. -/
  δ₁ : ℝ
  hδ₁ : 0 < δ₁
  hδ₁_lt : δ₁ < m
  C_P : ℝ
  hC_P : 0 ≤ C_P
  hPoisson_halfdisk_2d : ∀ κ : ℝ, 0 < κ → κ < δ₁ →
    |(κ / Real.pi) * (∫ k in Set.Ioo (-δ₁) δ₁,
        (if 0 < k then s k else star (s (-k))).re / (k ^ 2 + κ ^ 2)) -
      (1 + J0 (2 * Real.sqrt (m ^ 2 - κ ^ 2)) /
        (4 * Z ^ 2 * κ * (2 * Real.sqrt (m ^ 2 - κ ^ 2))))| ≤ C_P * κ


/-- Inputs for Section 6 (3D `φ⁴` and 3D Ising first slow-scattering bounds):
encodes `|s₀(k)| ≤ 1`, the paper's Eq. (6.7) (`hphase_3d`, derived in steps 2–3 using the method
of `[Goel223]` Prop 6.3), Eq. (6.8) (`hJ0_bv_unitary`), the paper's Eq. (6.3) with above-threshold
density `(1/π) Im J₀` (`hJ0_spec_rep`, derived from `[Goel223]` Prop 5.1 in steps 1 and 3), the
3D lower bound combining Prop 4.1, Eq. (6.4), and the step-4 Yukawa bubble comparison
(`hstrict_3d`), and three complex-analysis hypotheses stated directly on `J0_holo` and `J0_bv`
(`hPoisson_halfdisk`, `hLusinPrivalov`, `hHerglotz`). -/
structure Slow3DInputs where
  m : ℝ
  hm : 0 < m
  Z : ℝ
  hZ : 0 < Z
  /-- Contact term `c_lam ≥ 0` (`2 / (3 λ)` for 3D `φ⁴`, `0` for 3D Ising). -/
  c_lam : ℝ
  hc_lam : 0 ≤ c_lam
  /-- Measurable s-wave scattering element `s₀(k)` (`k > 0`) with `|s₀(k)| ≤ 1` a.e.
  (`[PartJ]` / `[PartTwo]` completeness + Poincaré intertwining, Eq. (6.1)). -/
  s0 : ℝ → ℂ
  hs0_meas : AEStronglyMeasurable s0 volume
  hs0_le_one : ∀ᵐ k : ℝ ∂volume, 0 < k → ‖s0 k‖ ≤ 1
  /-- Functions `J0_holo : ℂ → ℂ` and `J0_bv : ℝ → ℂ` (intended as `J_0(z)` on the slit disk
  and its upper-axis boundary value; analyticity and boundary-limit definitions are not encoded). -/
  J0_holo : ℂ → ℂ
  J0_bv : ℝ → ℂ
  hJ0_bv_meas : AEStronglyMeasurable J0_bv volume
  /-- Threshold radius `r > 0` (`2m + r < 3m`). -/
  r : ℝ
  hr : 0 < r
  hr_lt : r < m
  /-- Paper's Eq. (6.7) (derived in Section 6 steps 2–3 via boost formula (6.5), Eq. (6.6),
  Prop 3.1, and the method of `[Goel223]` Prop 6.3):
  `s₀(k) = 1 + i J_0_bv(M) / (8 Z² M)` a.e. for `M = 2√(m² + k²) ∈ (2m, 2m + r)`. -/
  hphase_3d : ∀ᵐ k : ℝ ∂volume, 0 < k → massFromK m k < 2 * m + r →
    s0 k = 1 + Complex.I * J0_bv (massFromK m k) / ((8 * Z ^ 2 * massFromK m k : ℝ) : ℂ)
  /-- Paper's Eq. (6.8) in energy variable `ε = M - 2m ∈ (0, r)`:
  `‖1 + i J_0_bv(2m + ε) / (8 Z² (2m + ε))‖ ≤ 1` a.e. -/
  hJ0_bv_unitary : ∀ᵐ ε : ℝ ∂volume, ε ∈ Set.Ioo (0 : ℝ) r →
    ‖1 + Complex.I * J0_bv (2 * m + ε) / ((8 * Z ^ 2 * (2 * m + ε) : ℝ) : ℂ)‖ ≤ 1
  /-- Paper's Eq. (6.3) with the step-3 above-threshold density `ρ(ε) = (1/π) Im J_0_bv(2m + ε)`
  (derived from `[Goel223]` Prop 5.1 in Section 6 steps 1 and 3; assumes no singular part on `(2m, 2m + r)`):
  `J_0(z) = h_reg(z) + nu0 / (2m - z) + ∫_0^r ρ(ε) / (2m + ε - z) dε`
  where `h_reg` is real on the real axis and `nu0 ≥ 0` (proved to be `0` in Lean). -/
  h_reg : ℂ → ℂ
  C_h : ℝ
  hC_h : 0 ≤ C_h
  hh_reg_cont : ContinuousOn h_reg (Metric.ball ((2 * m : ℝ) : ℂ) r)
  hh_reg_real : ∀ x : ℝ, |x - 2 * m| < r → (h_reg x).im = 0
  hh_reg_lip_real : ∀ τ : ℝ, 0 < τ → τ < r →
    |(h_reg ((2 * m - τ : ℝ) : ℂ)).re - (h_reg ((2 * m : ℝ) : ℂ)).re| ≤ C_h * τ
  hh_reg_im_bound : ∀ z : ℂ, ‖z - ((2 * m : ℝ) : ℂ)‖ < r / 2 → 0 < z.im →
    |(h_reg z).im| ≤ C_h * z.im
  nu0 : ℝ
  hnu0_nonneg : 0 ≤ nu0
  hJ0_spec_rep : ∀ z : ℂ, ‖z - ((2 * m : ℝ) : ℂ)‖ < r → (z.im ≠ 0 ∨ z.re < 2 * m) →
    J0_holo z = h_reg z + (nu0 : ℂ) / (((2 * m : ℝ) : ℂ) - z) +
      ∫ ε in Set.Ioo (0 : ℝ) r,
        (((J0_bv (2 * m + ε)).im / Real.pi : ℝ) : ℂ) / ((((2 * m + ε : ℝ) : ℂ)) - z)
  /-- Lower bound combining the paper's Prop 4.1, Eq. (6.4) (`O(κ²)` directional bound), and the
  Section 6 step-4 comparison of `𝓑(q)` with `yukawaBubble3D`: for `0 < τ < r`, with `z = 2m - τ`,
  `-Re J_0(z) ≥ 2 Z⁴ / (2 * (Z² / (16 π²)) * yukawaBubble3D m z + C_rem + c_lam) - C_dir * (m² - z²/4)`. -/
  C_rem : ℝ
  hC_rem : 0 ≤ C_rem
  C_dir : ℝ
  hC_dir : 0 ≤ C_dir
  hstrict_3d : ∀ τ : ℝ, 0 < τ → τ < r →
    let z := 2 * m - τ
    0 < 2 * (Z ^ 2 / (16 * Real.pi ^ 2)) * yukawaBubble3D m z + C_rem + c_lam ∧
    (2 * Z ^ 4) / (2 * (Z ^ 2 / (16 * Real.pi ^ 2)) * yukawaBubble3D m z + C_rem + c_lam) -
      C_dir * (m ^ 2 - z ^ 2 / 4) ≤ -(J0_holo (z : ℂ)).re
  /-- Classical half-disk Poisson integral representation (Rudin *RCA* Thm 11.12 / Garnett Ch. I)
  for bounded `J_0` on `{‖z - 2m‖ < r, Im z > 0}` (once `nu0 = 0` and `∫ ρ/ε < ∞` are proved):
  the difference between `Re J_0(2m + iy)` and the two-sided Poisson integral tends to `0` as `y ↓ 0`. -/
  hPoisson_halfdisk :
    nu0 = 0 →
    IntegrableOn (fun ε : ℝ => ((J0_bv (2 * m + ε)).im / Real.pi) / ε) (Set.Ioo (0 : ℝ) r) volume →
    Tendsto
      (fun y : ℝ =>
        (J0_holo (((2 * m : ℝ) : ℂ) + Complex.I * (y : ℂ))).re -
          ((∫ τ in Set.Ioo (0 : ℝ) r,
              (y / (Real.pi * (τ ^ 2 + y ^ 2))) * (J0_holo ((2 * m - τ : ℝ) : ℂ)).re) +
           (∫ ε in Set.Ioo (0 : ℝ) r,
              (y / (Real.pi * (ε ^ 2 + y ^ 2))) * (J0_bv (2 * m + ε)).re)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)
  /-- Classical Lusin–Privalov / F. & M. Riesz boundary uniqueness theorem (Rudin *RCA* Thm 17.18):
  if the bounded analytic function `J_0` is not identically zero on `(2m - r₁, 2m)`, then its
  boundary value `J_0_bv(2m + ε)` is nonzero for almost every `ε ∈ (0, r₁)`. -/
  hLusinPrivalov : ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r →
    (∃ τ : ℝ, 0 < τ ∧ τ < r₁ ∧ (J0_holo ((2 * m - τ : ℝ) : ℂ)).re ≠ 0) →
    ∀ᵐ ε : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) r₁)), J0_bv (2 * m + ε) ≠ 0
  /-- Classical Herglotz–Nevanlinna representation on a half-disk (Donoghue Ch. II /
  Rosenblum–Rovnyak Thm 5.3) applied to `Q = -1 / J_0`: for any radius `r₁ ∈ (0, r]` on which
  `Im J_0 > 0` on the upper half-disk `D_+(r₁)` and `-Re J_0(2m - τ) > 0` on `(0, r₁)`, there
  exists `C_H ≥ 0` such that on `(0, r₁ / 2)`, `Im(-1/J_0_bv) / (ε + τ)` is integrable and
  `(1/π) ∫_0^{r₁/2} (Im J_0_bv / ‖J_0_bv‖²) / (ε + τ) dε - C_H ≤ 1 / (-Re J_0(2m - τ))`. -/
  hHerglotz : ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r →
    (∀ z : ℂ, ‖z - ((2 * m : ℝ) : ℂ)‖ < r₁ → 0 < z.im → 0 < (J0_holo z).im) →
    (∀ τ : ℝ, 0 < τ → τ < r₁ → 0 < -(J0_holo ((2 * m - τ : ℝ) : ℂ)).re) →
    ∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ τ : ℝ, 0 < τ → τ < r₁ / 2 →
        IntegrableOn
          (fun ε : ℝ => ((J0_bv (2 * m + ε)).im / ‖J0_bv (2 * m + ε)‖ ^ 2) / (ε + τ))
          (Set.Ioo (0 : ℝ) (r₁ / 2)) volume ∧
        (1 / Real.pi) *
          (∫ ε in Set.Ioo (0 : ℝ) (r₁ / 2),
            ((J0_bv (2 * m + ε)).im / ‖J0_bv (2 * m + ε)‖ ^ 2) / (ε + τ)) - C_H
          ≤ 1 / (-(J0_holo ((2 * m - τ : ℝ) : ℂ)).re)


/-- Standalone resolvent & analytic-source inputs for Lemma 7.2 (`shp12:source`),
for any family `R z : H0 →L[ℂ] H0` of bounded linear maps on a complex Hilbert space `H0`
satisfying the four resolvent properties (intended for `(H_0 - z)⁻¹`, without an operator `H_0`
in Lean) together with the paper's Eq. (7.3) (`hJ0_eq_res`, derived from `[Goel223]` Prop 5.1
at total momentum zero). Contains no far-field or splitting-tower fields. -/
structure ResolventSourceInputs (H0 : Type*)
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0] where
  m : ℝ
  hm : 0 < m
  r_s : ℝ
  hr_s : 0 < r_s
  hr_s_lt : r_s < m
  R : ℝ → (H0 →L[ℂ] H0)
  hR_id : ∀ z₁ z₂ : ℝ, 2 * m - r_s < z₁ → z₁ < 2 * m → 2 * m - r_s < z₂ → z₂ < 2 * m →
    R z₁ - R z₂ = ((z₁ - z₂ : ℝ) : ℂ) • (R z₁).comp (R z₂)
  hR_symm : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m → ∀ x y : H0,
    inner ℂ x (R z y) = inner ℂ (R z x) y
  hR_pos : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m → ∀ x : H0,
    0 ≤ (inner ℂ x (R z x)).re
  hR_norm : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m → ∀ x : H0,
    ‖R z x‖ ≤ (2 * m - z)⁻¹ * ‖x‖
  wBar : ℝ → H0
  wBar' : ℝ → H0
  h_an : ℝ → ℝ
  h_an' : ℝ → ℝ
  C_w : ℝ
  hC_w : 0 ≤ C_w
  hwBar_deriv : ∀ ζ : ℝ, -(m ^ 2) < ζ → ζ ≤ 0 →
    HasDerivAt wBar (wBar' ζ) ζ ∧ ‖wBar' ζ‖ ≤ C_w
  hh_an_deriv : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m →
    HasDerivAt h_an (h_an' z) z ∧ |h_an' z| ≤ C_w
  J0 : ℝ → ℝ
  hJ0_eq_res : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m →
    J0 z = h_an z + (inner ℂ (wBar (z ^ 2 / 4 - m ^ 2)) (R z (wBar (z ^ 2 / 4 - m ^ 2)))).re

/-- The source resolvent vector `u_z = (H_0 - z)⁻¹ w̄(-κ²)` for `ResolventSourceInputs`. -/
noncomputable def ResolventSourceInputs.uVec {H0 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : ResolventSourceInputs H0) (z : ℝ) : H0 :=
  S.R z (S.wBar (z ^ 2 / 4 - S.m ^ 2))

/-- The source resolvent norm `‖u_z‖₀` for `ResolventSourceInputs`. -/
noncomputable def ResolventSourceInputs.uNorm {H0 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : ResolventSourceInputs H0) (z : ℝ) : ℝ :=
  ‖S.uVec z‖


/-! ## 3. Compared Theorems (Strict Four-Theorem Set) -/

/-- **Proposition 4.1 (`scat12:strict`, geometric margin, absolute convergence, and `r ↑ 1` strict negative bound):**
Given `S : StrictSignInputs` (any measurable function `S.U_j` obeying the paper's Proposition 2.3
product-gap bound `hUj_gap`, the regularized integration-by-parts identity `hibp` from the proof
of Prop 4.1, `[PartK]` Prop II.6.3 strict lower bound `hPartK_strict` with `c_lam ≥ 0`, and `r ↑ 1`
normalization limits `hsmear_lim`, `hpole_lim`, `hB_lim`, where `B` is any positive limit of `B_reg`),
for every `0 < z < 2 * S.m` and unit `e ∈ ℝ²`:
(1) there exists `ε > 0` satisfying the 4-point geometric convergence margin along some unit `u`;
(2) the Laplace transform `laplace4_3D S.U_j (scatMomenta3D S.m z e)` converges absolutely (`Integrable`);
(3) `laplace4_3D S.U_j (scatMomenta3D S.m z e) ≤ -(2 * S.Z ^ 4) / (S.B z e + S.c_lam) < 0`. -/
theorem prop_4_1_strict (S : StrictSignInputs)
    {z : ℝ} {e : Vec2} (hz0 : 0 < z) (hz2 : z < 2 * S.m) (he : ‖e‖ = 1) :
    (∃ ε : ℝ, 0 < ε ∧
      ∀ x : Fin 4 → Vec3,
        ∃ (u : Vec3) (t : Fin 4 → ℝ),
          IsProjOrder x u t ∧
          (∑ i : Fin 4, inner ℝ (scatMomenta3D S.m z e i) (x i)) -
            (S.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * S.m * (t 2 - t 1)) ≤
            -(ε * diam4 x)) ∧
    Integrable
      (fun y : Fin 3 → Vec3 =>
        S.U_j (embed3to4 y) *
          Real.exp (∑ i : Fin 3, inner ℝ (scatMomenta3D S.m z e i.castSucc) (y i)))
      volume ∧
    laplace4_3D S.U_j (scatMomenta3D S.m z e) ≤ -(2 * S.Z ^ 4) / (S.B z e + S.c_lam) ∧
    -(2 * S.Z ^ 4) / (S.B z e + S.c_lam) < 0 := by
  sorry

/-- **Theorem 5.2 (`line12:threshold`, threshold Poisson mean bound):**
Given `T : TwoDimInputs` (including the 2D Proposition 4.1 strict bound `hstrict_2d` and step-5
bubble estimate `hB2D_asymp` on `(2m - δ₀, 2m)`, the Theorem 5.1 vanishing reduction
`hGoel223_2d_vanish` — required by `TwoDimInputs` though unused in this proof — and Eq. (5.7)
before folding `hPoisson_halfdisk_2d`), there exist `C, δ > 0` such that for all `0 < κ < δ`,
`poissonMean2D T.s δ κ ≤ C * κ`. -/
theorem thm_5_2_line_threshold (T : TwoDimInputs) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ κ : ℝ, 0 < κ → κ < δ → poissonMean2D T.s δ κ ≤ C * κ := by
  sorry

/-- **Proposition 6.1 (`slow3:main`, factor-of-two slow-scattering bounds):**
Given `S : Slow3DInputs` (encoding the paper's Eq. (6.3) with above-threshold density
`hJ0_spec_rep`, Eq. (6.7) `hphase_3d`, Eq. (6.8) `hJ0_bv_unitary`, the 3D lower bound `hstrict_3d`
combining Prop 4.1, Eq. (6.4), and the Yukawa bubble comparison, and the three complex-analysis
hypotheses `hPoisson_halfdisk`, `hLusinPrivalov`, `hHerglotz` on `J0_holo` and `J0_bv`),
for every `ε > 0`, eventually as `κ → 0⁺`,
`π² / 4 - ε ≤ scat3DMean S.s0 κ ≤ π² / 2 + ε`. -/
theorem prop_6_1_slow3_bounds (S : Slow3DInputs) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (κ : ℝ) in 𝓝[>] (0 : ℝ),
        Real.pi ^ 2 / 4 - ε ≤ scat3DMean S.s0 κ ∧
        scat3DMean S.s0 κ ≤ Real.pi ^ 2 / 2 + ε := by
  sorry

/-- **Lemma 7.2 (`shp12:source`, derivative identity, source difference, monotonicity, and blowup):**
Given `S : ResolventSourceInputs H0` (any family `S.R z` of bounded linear maps on a complex
Hilbert space `H0` satisfying the four resolvent properties, together with the paper's Eq. (7.3)
`S.hJ0_eq_res`, derived from `[Goel223]` Prop 5.1 at total momentum zero), and the explicit
Eq. (7.1) hypotheses `S.J0 → 0` and `-S.J0 ≥ c * relKappa S.m` as `z ↑ 2m` (proved in Sections 5–6
of the paper):
(1) for every `z ∈ (2m - r_s, 2m)`, `J_0'(z) = ‖u_z‖² + O(1 + ‖u_z‖)`;
(2) `z ↦ ‖S.R z (S.wBar 0)‖` is nondecreasing on `(2m - r_s, 2m)` and
    `|‖u_z‖ - ‖S.R z (S.wBar 0)‖| ≤ C_w m`;
(3) `‖u_z‖ → ∞` as `z ↑ 2m`.
(The weak-limit and `M ≥ 2m + ε` claims of Lemma 7.2 are not stated here.) -/
theorem lem_7_2_source {H0 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : ResolventSourceInputs H0)
    (hJ0_tendsto : Tendsto S.J0 (𝓝[<] (2 * S.m)) (𝓝 0))
    (hJ0_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * S.m), c * relKappa S.m z ≤ -S.J0 z) :
    (∀ z : ℝ, 2 * S.m - S.r_s < z → z < 2 * S.m →
      ∃ dJ : ℝ, HasDerivAt S.J0 dJ z ∧
        |dJ - (S.uNorm z) ^ 2| ≤ (S.C_w + 2 * S.m * S.C_w) * (1 + S.uNorm z)) ∧
    MonotoneOn (fun z : ℝ => ‖S.R z (S.wBar 0)‖) (Set.Ioo (2 * S.m - S.r_s) (2 * S.m)) ∧
    (∀ z : ℝ, 2 * S.m - S.r_s < z → z < 2 * S.m →
      |S.uNorm z - ‖S.R z (S.wBar 0)‖| ≤ S.C_w * S.m) ∧
    Tendsto S.uNorm (𝓝[<] (2 * S.m)) atTop := by
  sorry

end HardDiskScattering
