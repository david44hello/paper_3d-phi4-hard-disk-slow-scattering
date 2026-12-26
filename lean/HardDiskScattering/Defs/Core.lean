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

/-- Relativistic single-particle energy `ω_m(p) = √(m² + ‖p‖²)`. -/
noncomputable def dispEnergy (m : ℝ) {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (m ^ 2 + ‖p‖ ^ 2)

/-- Below-threshold Euclidean relative momentum `κ(m, z) = √(m² - z²/4)` for `0 < z < 2m`. -/
noncomputable def relKappa (m z : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 - z ^ 2 / 4)

/-- Two-particle invariant mass `M(m, k) = 2 √(m² + k²)` as a function of scalar relative momentum `k`. -/
noncomputable def massFromK (m k : ℝ) : ℝ :=
  2 * Real.sqrt (m ^ 2 + k ^ 2)

/-- Logarithmic scale `Λ(κ) = (1 / (16 π m Z²)) log(1 / κ)` governing 3D threshold scattering. -/
noncomputable def Lambda3D (m Z κ : ℝ) : ℝ :=
  (1 / (16 * Real.pi * m * Z ^ 2)) * Real.log (1 / κ)

/-- Amputation polynomial `Q(r) = ∏_{s ∈ D} (r + s²) / (s² - m²)` of Section 2.1, Eq. (2.1). -/
noncomputable def QPoly (D : Finset ℝ) (m r : ℝ) : ℝ :=
  ∏ s ∈ D, (r + s ^ 2) / (s ^ 2 - m ^ 2)

/-- Exact squared `L²`-norm of the free Green function `g_κ = (-Δ + κ²)⁻¹ δ` on `ℝᵈ` for `d = 1, 2`. -/
noncomputable def greenNormSq (d : ℕ) (κ : ℝ) : ℝ :=
  if d = 1 then 1 / (4 * κ ^ 3) else 1 / (4 * Real.pi * κ ^ 2)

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

/-- Threshold `L²`-mean distance to `-1` in 2D: `(1/ε) * ∫_0^ε ‖s(k) + 1‖² dk`. -/
noncomputable def scat2DMean (s : ℝ → ℂ) (ε : ℝ) : ℝ :=
  (1 / ε) * ∫ k in Set.Ioo (0 : ℝ) ε, ‖s k + 1‖ ^ 2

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

/-- Disjointness of two sets of unit directions modulo antipodal identification `e ~ -e`. -/
def DisjointModAntipodal (U V : Set Vec2) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, u ≠ v ∧ u ≠ -v

/-- Unit circle in `ℝ²`. -/
def UnitCircle2 : Set Vec2 := {e : Vec2 | ‖e‖ = 1}

/-! ## 2. Typed Input Structures for Section 2 (Decay in Time)

`DecayInputs` bundles published companion QFT theorems (`[PW]`, `[PartJ]` Thm I.1.2, Thm I.10.1,
Eq. I.2.2; `[PartK]` Thm II.5.1, Lem II.5.2, Eq. II.7.1; `[PartFour]` Lem 3.3).
Notice that `hjVec_spec` uses the true relativistic energy `dispEnergy s p = √(s² + ‖p‖²)`
(so Lemma 2.1's `H ≥ M` step is proved in Lean, not assumed), and `E4_clip` / `covJ_clip` are
parametrized by the projection unit vector `u` and clipping cutoff `D`. -/

/-- Published Euclidean field, Markov semigroup, and mass-spectrum inputs for Section 2
(`d_sp` is spatial dimension: `d_sp = 2` for 3D QFT, `d_sp = 1` for 2D QFT). -/
structure DecayInputs (d_sp : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Lightest particle mass `m > 0`. -/
  m : ℝ
  hm : 0 < m
  /-- Spectral threshold `mBar ∈ (2m, 3m)`. -/
  mBar : ℝ
  hmBar_lo : 2 * m < mBar
  hmBar_hi : mBar < 3 * m
  /-- Finite set `D ⊂ (m, mBar]` of odd particle masses (`[PartK]` Thm II.5.1(ii)). -/
  oddMasses : Finset ℝ
  hoddMasses : ∀ s ∈ oddMasses, m < s ∧ s ≤ mBar
  /-- Vacuum vector `Ω` (`‖Ω‖ = 1`). -/
  vac : H
  hvac_norm : ‖vac‖ = 1
  /-- Unitary flip involution `F` (`[PartK]` Sec 2). -/
  flip : H →L[ℂ] H
  hflip_sq : ∀ v : H, flip (flip v) = v
  hflip_vac : flip vac = vac
  hflip_norm : ∀ v : H, ‖flip v‖ = ‖v‖
  /-- Euclidean contraction semigroup `T(t) = e^{-tH}` for `t ≥ 0` (`[PartJ]` Thm I.1.2(i)). -/
  semigroup : ℝ → (H →L[ℂ] H)
  hsemi_zero : semigroup 0 = ContinuousLinearMap.id ℂ H
  hsemi_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    semigroup (s + t) = (semigroup s).comp (semigroup t)
  hsemi_contr : ∀ t : ℝ, 0 ≤ t → ∀ v : H, ‖semigroup t v‖ ≤ ‖v‖
  hsemi_symm : ∀ t : ℝ, 0 ≤ t → ∀ u v : H,
    inner ℂ u (semigroup t v) = inner ℂ (semigroup t u) v
  hsemi_flip : ∀ t : ℝ, 0 ≤ t → ∀ v : H, flip (semigroup t v) = semigroup t (flip v)
  hsemi_vac : ∀ t : ℝ, 0 ≤ t → semigroup t vac = vac
  /-- Published even mass gap (`[PartK]` Thm II.5.1(i)): `H ≥ 2m` on even vectors orthogonal to `Ω`. -/
  heven_gap : ∀ t : ℝ, 0 ≤ t → ∀ w : H,
    flip w = w → inner ℂ vac w = 0 →
    ‖semigroup t w‖ ≤ Real.exp (-2 * m * t) * ‖w‖
  /-- Joint mass-momentum spectral measure of the smeared field `b * X` in the one-field
  representation (`[PartK]` Thm II.5.1(ii)–(iii), Lem II.5.2, Eq. (II.5.3)), supported on
  `{sp | m ≤ sp.1}` with no mass in `(m, mBar] \ D`. -/
  specMeasure : Measure (ℝ × EuclideanSpace ℝ (Fin d_sp))
  hspec_finite : IsFiniteMeasure specMeasure
  hspec_support : specMeasure {sp : ℝ × EuclideanSpace ℝ (Fin d_sp) | m ≤ sp.1}ᶜ = 0
  hspec_gap : specMeasure {sp : ℝ × EuclideanSpace ℝ (Fin d_sp) |
    sp.1 ∈ Set.Ioc m mBar ∧ sp.1 ∉ oddMasses} = 0
  /-- Spectral representation of `⟪j(e₀)Ω, e^{-tH} j(e₀)Ω⟫` via the multiplier `(m² - s²) Q(-s²)`
  and relativistic energy `ω_s(p) = √(s² + ‖p‖²)` (`[PartK]` Lem II.5.2, Eq. (II.5.3)). -/
  jVec : H
  hjVec_odd : flip jVec = -jVec
  hjVec_spec : ∀ t : ℝ, 0 ≤ t →
    (inner ℂ jVec (semigroup t jVec)).re =
      ∫ sp : ℝ × EuclideanSpace ℝ (Fin d_sp),
        ((m ^ 2 - sp.1 ^ 2) * QPoly oddMasses m (-(sp.1 ^ 2))) ^ 2 *
          Real.exp (-(t * dispEnergy sp.1 sp.2)) ∂specMeasure
  hjVec_spec_int : ∀ t : ℝ, 0 ≤ t →
    Integrable (fun sp : ℝ × EuclideanSpace ℝ (Fin d_sp) =>
      ((m ^ 2 - sp.1 ^ 2) * QPoly oddMasses m (-(sp.1 ^ 2))) ^ 2 *
        Real.exp (-(t * dispEnergy sp.1 sp.2))) specMeasure
  /-- Two-point covariance `E[j(x)j(y)]` and its reflection-positivity identity for `‖x - y‖ ≥ 2`
  (`[PartJ]` Thm I.1.2(i) and Euclidean rotation invariance `[PW]`). -/
  covJ : EuclideanSpace ℝ (Fin (d_sp + 1)) → EuclideanSpace ℝ (Fin (d_sp + 1)) → ℝ
  hcovJ_symm : ∀ x y : EuclideanSpace ℝ (Fin (d_sp + 1)), covJ x y = covJ y x
  hcovJ_refl : ∀ x y : EuclideanSpace ℝ (Fin (d_sp + 1)), 2 ≤ ‖x - y‖ →
    covJ x y = (inner ℂ jVec (semigroup (‖x - y‖ - 2) jVec)).re
  C_cov0 : ℝ
  hC_cov0 : 0 ≤ C_cov0
  hcovJ_short : ∀ x y : EuclideanSpace ℝ (Fin (d_sp + 1)), ‖x - y‖ < 2 → |covJ x y| ≤ C_cov0
  /-- Raw 4-point expectation `E4` of the amputated smeared field `j`. -/
  E4 : (Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) → ℝ
  /-- Exponential moment exponent `pExp > 1` (`7/3` in 3D `[PartJ]` Eq. I.2.2; `2` in 2D `[PartK]` Eq. II.7.1). -/
  pExp : ℝ
  hpExp : 1 < pExp
  C_mom : ℝ
  hC_mom : 0 < C_mom
  /-- Direction-dependent clipped 4-point expectation `E4_clip u D x` and clipped pair-product
  `covJ_clip u D x` obtained by replacing inner-slab factors along unit direction `u` by
  `max(-D, min(D, a_i))`, with Hölder clipping errors controlled by the exponential tail
  `exp(C_mom (1 + |t|^pExp))` (`[PartJ]` Eq. I.2.2, `[PartK]` Eq. II.7.1). -/
  E4_clip : EuclideanSpace ℝ (Fin (d_sp + 1)) → ℝ → (Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) → ℝ
  covJ_clip : EuclideanSpace ℝ (Fin (d_sp + 1)) → ℝ → (Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) → ℝ
  hE4_clip_err : ∀ (u : EuclideanSpace ℝ (Fin (d_sp + 1))) (D : ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))), ‖u‖ = 1 → 1 ≤ D →
    ∀ t : ℝ, 0 < t →
      |E4 x - E4_clip u D x| ≤ C_mom * Real.exp ((C_mom * (1 + t ^ pExp) - t * D) / 4)
  hcovJ_clip_err : ∀ (u : EuclideanSpace ℝ (Fin (d_sp + 1))) (t_ord : Fin 4 → ℝ) (D : ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) (σ : Equiv.Perm (Fin 4)),
    ‖u‖ = 1 → t_ord 0 ≤ t_ord 1 → t_ord 1 ≤ t_ord 2 → t_ord 2 ≤ t_ord 3 →
    (∀ i, t_ord i = inner ℝ u (x (σ i))) → 1 ≤ D → 2 < t_ord 2 - t_ord 1 →
    ∀ s : ℝ, 0 < s →
      |covJ (x (σ 0)) (x (σ 1)) * covJ (x (σ 2)) (x (σ 3)) - covJ_clip u D x| ≤
        C_mom * Real.exp ((C_mom * (1 + s ^ pExp) - s * D) / 4)
  /-- Uniform bound on `E4` when no cut is present (`g₁, g₂, g₃ ≤ 2`). -/
  hE4_unif : ∀ x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)), |E4 x| ≤ C_mom
  /-- Sharp-time Markov slab representation (`[PartJ]` Thm I.10.1 / `[PartFour]` Lem 3.3):
  for any ordered projection `t 0 ≤ t 1 ≤ t 2 ≤ t 3` onto a unit direction `u`, with gaps
  `g₁ = t 1 - t 0`, `g₂ = t 2 - t 1`, `g₃ = t 3 - t 2`, and `D ≥ 1`, there exist left/right
  group vectors `uL, vR` (with `‖uL‖, ‖vR‖ ≤ C_mom`, and when a cut is present at `g₁` or `g₃`,
  the outer single-point vector is `jVec` up to a unitary translation) and middle bounded slab
  operators `B_mid` with `‖B_mid‖ ≤ D` per clipped point, respecting parity `flip`. -/
  hMarkov_no_g2 : ∀ (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)))
    (u : EuclideanSpace ℝ (Fin (d_sp + 1))) (t : Fin 4 → ℝ) (D : ℝ),
    IsProjOrder x u t → 1 ≤ D → t 2 - t 1 ≤ 2 →
    (2 < t 1 - t 0 ∨ 2 < t 3 - t 2) →
    ∃ (uL vR : H) (B : H →L[ℂ] H),
      ‖uL‖ ≤ C_mom ∧ ‖vR‖ ≤ C_mom ∧
      (2 < t 1 - t 0 → ∀ s : ℝ, 0 ≤ s → ‖semigroup s uL‖ ≤ ‖semigroup s jVec‖) ∧
      (2 < t 3 - t 2 → ∀ s : ℝ, 0 ≤ s → ‖semigroup s vR‖ ≤ ‖semigroup s jVec‖) ∧
      (∀ w : H, ‖B w‖ ≤ D ^ 2 * ‖w‖) ∧
      E4_clip u D x =
        (inner ℂ (semigroup (max 0 (t 1 - t 0 - 2)) uL)
          (B (semigroup (max 0 (t 3 - t 2 - 2)) vR))).re
  hMarkov_with_g2 : ∀ (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)))
    (u : EuclideanSpace ℝ (Fin (d_sp + 1))) (t : Fin 4 → ℝ) (D : ℝ)
    (σ : Equiv.Perm (Fin 4)),
    ‖u‖ = 1 → t 0 ≤ t 1 → t 1 ≤ t 2 → t 2 ≤ t 3 →
    (∀ i, t i = inner ℝ u (x (σ i))) → 1 ≤ D → 2 < t 2 - t 1 →
    ∃ (uL vR : H) (B2 B3 : H →L[ℂ] H),
      ‖uL‖ ≤ C_mom ∧ ‖vR‖ ≤ C_mom ∧
      (2 < t 1 - t 0 → ∀ s : ℝ, 0 ≤ s → ‖semigroup s uL‖ ≤ ‖semigroup s jVec‖) ∧
      (2 < t 3 - t 2 → ∀ s : ℝ, 0 ≤ s → ‖semigroup s vR‖ ≤ ‖semigroup s jVec‖) ∧
      (∀ w : H, ‖B2 w‖ ≤ D * ‖w‖) ∧ (∀ w : H, ‖B3 w‖ ≤ D * ‖w‖) ∧
      (let wL := B2 (semigroup (max 0 (t 1 - t 0 - 2)) uL)
       let wR := B3 (semigroup (max 0 (t 3 - t 2 - 2)) vR)
       flip wL = wL ∧ flip wR = wR ∧
       E4_clip u D x - covJ_clip u D x =
         (inner ℂ wL (semigroup (t 2 - t 1 - 2) wR) -
          inner ℂ wL vac * inner ℂ vac wR).re)

/-- The fourth cumulant `U_j(x₀, x₁, x₂, x₃)` of the amputated field `j`. -/
noncomputable def DecayInputs.U_j {d_sp : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (I : DecayInputs d_sp H)
    (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) : ℝ :=
  I.E4 x - I.covJ (x 0) (x 1) * I.covJ (x 2) (x 3)
         - I.covJ (x 0) (x 2) * I.covJ (x 1) (x 3)
         - I.covJ (x 0) (x 3) * I.covJ (x 1) (x 2)

/-- Abstract `n`-step sharp-time Markov chain on `H` for Lemma 2.2 (`[PartJ]` Thm I.10.1). -/
structure MarkovSlabData (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  semigroup : ℝ → (H →L[ℂ] H)
  slabExpect : ∀ (n : ℕ), (Fin (n + 1) → ℝ) → (Fin n → (H →L[ℂ] H)) → H → H → ℂ
  hstep_zero : ∀ (g0 : ℝ) (u v : H),
    slabExpect 0 (fun _ => g0) Fin.elim0 u v = inner ℂ u (semigroup g0 v)
  hstep_succ : ∀ (n : ℕ) (gaps : Fin (n + 2) → ℝ) (B : Fin (n + 1) → (H →L[ℂ] H)) (u v : H),
    slabExpect (n + 1) gaps B u v =
      slabExpect n (Fin.init gaps) (Fin.init B) u
        (B (Fin.last n) (semigroup (gaps (Fin.last (n + 1))) v))

/-- Iterated product `e^{-g₀ H} B₀ e^{-g₁ H} ... B_{n-1} e^{-g_n H}` on `H`. -/
noncomputable def slabChainOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℝ → (H →L[ℂ] H)) :
    ∀ (n : ℕ), (Fin (n + 1) → ℝ) → (Fin n → (H →L[ℂ] H)) → (H →L[ℂ] H)
  | 0, gaps, _ => T (gaps 0)
  | n + 1, gaps, B =>
      (slabChainOp T n (Fin.init gaps) (Fin.init B)).comp
        ((B (Fin.last n)).comp (T (gaps (Fin.last (n + 1)))))

/-! ## 3. Typed Input Structure for Section 3 (Two Distant Smeared Fields)

`SourceLimitInputs` parametrizes the Lipschitz constant `C_unif s f` by `(s, f)` (matching
TeX Section 3, where `‖z_τ‖ ≤ C(s, f)` and `‖I(k)‖ ≤ C(s, f) sup |η|`). -/

/-- Typed input structure for `prop_3_1_limit` (Section 3, kept in library). -/
structure SourceLimitInputs (H ΓH : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ΓH] [InnerProductSpace ℂ ΓH] [CompleteSpace ΓH] where
  m : ℝ
  hm : 0 < m
  mSharp : ℝ
  hmSharp : m < mSharp
  Ω_plus : ΓH →L[ℂ] H
  Ω_minus : ΓH →L[ℂ] H
  Θ_H : H → H
  Θ_Γ : ΓH → ΓH
  hΘ_H_inv : ∀ v : H, Θ_H (Θ_H v) = v
  hΘ_H_dist : ∀ u v : H, ‖Θ_H u - Θ_H v‖ = ‖u - v‖
  hΘ_intertwine : ∀ x : ΓH, Ω_minus x = Θ_H (Ω_plus (Θ_Γ x))
  Eta : Type
  etaNorm : Eta → ℝ
  etaConj : Eta → Eta
  etaSub : Eta → Eta → Eta
  isGevrey : Eta → Prop
  heta_dense : ∀ (η : Eta) (ε : ℝ), 0 < ε → ∃ η' : Eta, isGevrey η' ∧ etaNorm (etaSub η η') < ε
  Prof : Type
  profNat : Prof → Prof
  evolvedVec : ℝ → Eta → Prof → ℝ → H
  asymptState : ℝ → Eta → Prof → ΓH
  /-- `(s, f)`-dependent bound (uniform in `τ`) on `η`-dependence (TeX Sec 3 Step 2). -/
  C_unif : ℝ → Prof → ℝ
  hC_unif : ∀ (s : ℝ) (f : Prof), 0 ≤ C_unif s f
  hevolved_lip : ∀ (s : ℝ) (η₁ η₂ : Eta) (f : Prof) (τ : ℝ),
    ‖evolvedVec s η₁ f τ - evolvedVec s η₂ f τ‖ ≤ C_unif s f * etaNorm (etaSub η₁ η₂)
  hasympt_lip : ∀ (s : ℝ) (η₁ η₂ : Eta) (f : Prof),
    ‖Ω_plus (asymptState s η₁ f) - Ω_plus (asymptState s η₂ f)‖ ≤
      C_unif s f * etaNorm (etaSub η₁ η₂)
  hΘ_evolved : ∀ (s : ℝ) (η : Eta) (f : Prof) (τ : ℝ),
    Θ_H (evolvedVec s η f (-τ)) = evolvedVec s (etaConj η) (profNat f) τ
  hΘ_asympt : ∀ (s : ℝ) (η : Eta) (f : Prof),
    Θ_Γ (asymptState s η f) = asymptState s (etaConj η) (profNat f)
  rawProdVec : ℝ → Eta → Prof → ℝ → H
  energyVec : ℝ → Eta → Prof → ℝ → H
  largeProdVec : ℝ → Eta → Prof → ℝ → H
  hstep2_H2 : ∀ (s : ℝ) (η : Eta) (f : Prof), isGevrey η →
    Tendsto (fun τ : ℝ => ‖evolvedVec s η f τ - rawProdVec s η f τ‖) atTop (𝓝 0)
  hstep3_intertwine : ∀ (s : ℝ) (η : Eta) (f : Prof), isGevrey η →
    Tendsto (fun τ : ℝ => ‖rawProdVec s η f τ - energyVec s η f τ‖) atTop (𝓝 0)
  hstep4_compare : ∀ (s : ℝ) (η : Eta) (f : Prof), isGevrey η →
    Tendsto (fun τ : ℝ => ‖energyVec s η f τ - largeProdVec s η f τ‖) atTop (𝓝 0)
  hstep4_lem520 : ∀ (s : ℝ) (η : Eta) (f : Prof), isGevrey η →
    Tendsto (fun τ : ℝ => largeProdVec s η f τ) atTop (𝓝 (Ω_plus (asymptState s η f)))

/-! ## 4. Typed Input Structures for Sections 4 & 5 (Scattering in 3D and 2D)

In `StrictSignInputs`, `laplace4_3D U_j q` is the actual Bochner integral over `(ℝ³)³`.
Both absolute convergence (`Integrable`) and the `r ↑ 1` dominated-convergence limit (`hUj_lim`)
are PROVED in `Sec4Scatter3D.lean` directly from the Proposition 2.3 product-gap bound and
compactness geometric margin — neither is assumed.

In `TwoDimInputs`, `hstrict_2d` and `hB2D_asymp` are restricted to a threshold neighborhood
`(2m - δ₀, 2m)` (`0 < δ₀ < m`), matching TeX Section 5.3, and `hPoisson_halfdisk_2d` records
Eq. (5.7) before even-symmetry folding (incorporating steps 1–4 of Section 5.3); the even-symmetry
folding to `poissonMean2D` is proved in `Sec5TwoDim.lean`. -/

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

/-- Published reduction inputs from `[Goel223]` (Prop 5.1, Lem 6.1, Prop 6.3, Cor 6.4, Sec 6.4)
for Theorem 1.1 (`thm:scatter`, 3D `φ⁴` scattering). -/
structure Scattering3DInputs (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  strict : StrictSignInputs
  Packet : Type
  freeInner : Packet → Packet → ℂ
  scatInner : Packet → Packet → ℂ
  inRegion : Set ℝ → ℝ → Set Vec2 → Packet → Prop
  hdisjoint_orth : ∀ (I : Set ℝ) (rP : ℝ) (U V : Set Vec2) (f g : Packet),
    inRegion I rP U f → inRegion I rP V g → DisjointModAntipodal U V →
    freeInner g f = 0
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  /-- Published `[Goel223]` Prop 6.3 + Cor 6.4 + Sec 6.4 (with Lem 6.2 replaced by Prop 3.1):
  if `⟨Ω_+ g, Ω_- f⟩ = ⟨g, f⟩` for all packets in `(I, B(0, rP), U, V)` with `I ⊆ (2m, 2m+ε₀)`
  open nonempty, `rP > 0`, and `U, V ⊆ S¹` open nonempty, then analytic continuation across `I`
  to real `z < 2m` near `2m` forces `laplace4_3D U_j (scatMomenta3D m z e) = 0` for some
  `z ∈ (0, 2m)` and unit `e`. -/
  hGoel223_vanish : ∀ (I : Set ℝ) (rP : ℝ) (U V : Set Vec2),
    IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * strict.m) (2 * strict.m + ε₀) →
    0 < rP →
    IsOpen U → (U ∩ UnitCircle2).Nonempty →
    IsOpen V → (V ∩ UnitCircle2).Nonempty →
    (∀ f g : Packet, inRegion I rP U f → inRegion I rP V g → scatInner g f = freeInner g f) →
    ∃ (z : ℝ) (e : Vec2), 0 < z ∧ z < 2 * strict.m ∧ ‖e‖ = 1 ∧
      laplace4_3D strict.U_j (scatMomenta3D strict.m z e) = 0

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

/-! ## 5. Typed Input Structure for Section 6 (3D Slow Particles: First Bounds)

`Slow3DInputs` takes the `[Goel223]` Prop 5.1 spectral representation Eq. (6.3) directly
(`J0_holo z = h_reg z + nu0 / (2m - z) + ∫_0^r ρ(ε) / (2m + ε - z) dε`), together with
`[Goel223]` Prop 6.3 (`hphase_3d`), Prop 4.1 + Eq. (6.4) (`hstrict_3d`), and three classical
complex-analysis theorems (half-disk Poisson integral, Lusin–Privalov / F. & M. Riesz boundary
non-vanishing, and Herglotz–Nevanlinna representation on a half-disk).

In `Sec6Slow3D.lean`, Lean PROVES:
- `nu0 = 0`, `∫_0^r ρ(ε) / ε dε < ∞`, `u0 ≥ 0`, and Eq. (6.10) (`hu_rep`);
- `∃ r₁ ∈ (0, r], ∀ τ ∈ (0, r₁), 0 < -J_0(2m - τ)` (eliminating `hpos_r'`);
- `hPoisson_right` (via DCT for `J_0(2m + iy) → -u₀` and left-side Poisson average `→ -u₀ / 2`);
- `∫_0^r ρ(ε) / ε² dε = ∞` (no-zero theorem);
- `∃ r₂ ∈ (0, r₁], ∀ z ∈ D_+(r₂), 0 < Im J_0(z)` (via Fatou's lemma);
- `J_0_bv(2m + ε) ≠ 0` a.e. on `(0, r₂)` (via Lusin–Privalov, eliminating `hJ0_bv_ae_ne`);
- Herglotz upper bound on `-J_0(2m - τ)`, Tauberian transfer, and Proposition 6.1! -/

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

/-- Real below-threshold amplitude `J_0(z) = Re J_0_holo(z)` for `Slow3DInputs`. -/
noncomputable def Slow3DInputs.J0 (S : Slow3DInputs) (z : ℝ) : ℝ :=
  (S.J0_holo (z : ℂ)).re

/-! ## 6. Typed Input Structures for Section 7 (Sharp Slow-Scattering Limits)

In `SharpLimitInputs`, Eq. (7.3) (`J_0(z) = h(z) + ⟨w̄(-κ²), (H_0 - z)⁻¹ w̄(-κ²)⟩₀`) is expressed
directly via the resolvent `R z = (H_0 - z)⁻¹` obeying the textbook first resolvent identity,
symmetry, positivity, and norm bound `(2m - z)⁻¹`.
All parts of Lemma 7.2 (`J_0'(z) = ‖u_z‖² + O(1 + ‖u_z‖)`, `‖u_z - u_{0,z}‖ ≤ C`, monotonicity of
`‖u_{0,z}‖`, and blowup `‖u_z‖ → ∞`) are PROVED in `Sec7Sharp.lean` directly from these resolvent
axioms! -/

/-- Auxiliary structure for Proposition 7.5 (`shp12:loose`). -/
structure LooseFamilyData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  N0 : ℝ
  hN0 : 0 < N0
  c1 : ℝ
  hc1 : 0 < c1
  c2 : ℝ
  hc2 : 0 < c2
  C_split : ℝ
  hC_split : 0 ≤ C_split
  w : ℝ → H
  Vu : ℝ → ℝ → H
  w_rem : ℝ → ℝ → H
  W1 : ℝ → ℝ → H
  W2 : ℝ → ℝ → H
  V2f : ℝ → ℝ → H
  hw_rem_def : ∀ ρ L : ℝ, w_rem ρ L = w L - Vu ρ L
  hsplit_approx : ∀ ρ : ℝ, 1 ≤ ρ →
    ∀ᶠ (L : ℝ) in atTop,
      ‖w_rem ρ L - (W1 ρ L + W2 ρ L)‖ ≤ C_split * (ρ / c2) ^ (-(1 / 2 : ℝ))
  hW1_bound : ∀ ρ : ℝ, 1 ≤ ρ →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ (L : ℝ) in atTop,
        |(inner ℂ (W1 ρ L) (w_rem ρ L)).re| ≤ C_split * (ρ / c2)⁻¹ + δ
  hW2_back : ∀ ρ : ℝ, 1 ≤ ρ →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ (L : ℝ) in atTop,
        ‖W2 ρ L - V2f ρ L‖ ≤
          C_split * ((ρ / c2) ^ (-(1 / 3 : ℝ)) + Real.exp (-c1 * Real.sqrt ρ)) + δ
  hV2f_perp : ∀ ρ : ℝ, 1 ≤ ρ →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ (L : ℝ) in atTop,
        |(inner ℂ (V2f ρ L) (w_rem ρ L)).re| ≤ C_split * Real.exp (-c1 * Real.sqrt ρ) + δ
  hw_rem_bdd : ∀ ρ : ℝ, 1 ≤ ρ →
    ∀ᶠ (L : ℝ) in atTop, ‖w_rem ρ L‖ ≤ C_split

/-- Auxiliary data for Lemma 7.6 (`shp12:back`, kept in library). -/
structure BackTowerData where
  L_star : ℝ
  hL_star : 1 ≤ L_star
  scales : ℕ → ℝ
  hscales_base : scales 0 = L_star
  hscales_grow : ∀ k : ℕ, 2 * scales k ≤ scales (k + 1)
  C_err : ℝ
  hC_err : 0 ≤ C_err
  stepErr : ℕ → ℝ
  hstepErr_nonneg : ∀ k : ℕ, 0 ≤ stepErr k
  hstepErr_le : ∀ k : ℕ, stepErr k ≤ C_err * (scales k) ^ (-(1 / 3 : ℝ))

/-- Auxiliary data for Lemma 7.3 (`shp12:pairs`, kept in library). -/
structure PairCumulantData (d_sp : ℕ) where
  m : ℝ
  hm : 0 < m
  C_pair : ℝ
  hC_pair : 0 ≤ C_pair
  U_psi : (Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) → ℝ
  hpair01_23 : ∀ x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)),
    |U_psi x| ≤ C_pair * Real.exp (-m * (‖x 0 - x 1‖ + ‖x 2 - x 3‖))
  hpair02_13 : ∀ x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)),
    |U_psi x| ≤ C_pair * Real.exp (-m * (‖x 0 - x 2‖ + ‖x 1 - x 3‖))
  hpair03_12 : ∀ x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)),
    |U_psi x| ≤ C_pair * Real.exp (-m * (‖x 0 - x 3‖ + ‖x 1 - x 2‖))

/-- Inputs for Section 7 (`d_sp = 1` for 2D QFT, `d_sp = 2` for 3D QFT / 3D Ising),
with Hilbert space `H` (full space) and `H0` (total-momentum-zero fiber `h`).
Note: `J_0(z) → 0` and `-J_0(z) ≥ c κ` are NOT fields here — they are proved in Sections 5–6.
Moreover, all of Lemma 7.2 (`J_0'(z) = ‖u_z‖² + O(1 + ‖u_z‖)`, `‖u_z - u_{0,z}‖ ≤ C`,
monotonicity of `‖u_{0,z}‖`, and blowup `‖u_z‖ → ∞`) is PROVED in `Sec7Sharp.lean` from the
first resolvent identity and Eq. (7.3)! -/
structure SharpLimitInputs (d_sp : ℕ) (H H0 : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0] where
  hd_sp : d_sp = 1 ∨ d_sp = 2
  m : ℝ
  hm : 0 < m
  Z : ℝ
  hZ : 0 < Z
  t0 : ℝ
  ht0 : 1 < t0
  /-- Neighborhood `(2m - r_s, 2m)` where Section 7 applies. -/
  r_s : ℝ
  hr_s : 0 < r_s
  hr_s_lt : r_s < m
  /-- Textbook resolvent family `R z = (H_0 - z)⁻¹` of the self-adjoint operator `H_0 ≥ 2m` on
  the zero-momentum fiber `H0` (`[Goel223]` Prop 5.1; Reed–Simon Vol. I Ch. VIII). -/
  R : ℝ → (H0 →L[ℂ] H0)
  hR_id : ∀ z₁ z₂ : ℝ, 2 * m - r_s < z₁ → z₁ < 2 * m → 2 * m - r_s < z₂ → z₂ < 2 * m →
    R z₁ - R z₂ = ((z₁ - z₂ : ℝ) : ℂ) • (R z₁).comp (R z₂)
  hR_symm : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m → ∀ x y : H0,
    inner ℂ x (R z y) = inner ℂ (R z x) y
  hR_pos : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m → ∀ x : H0,
    0 ≤ (inner ℂ x (R z x)).re
  hR_norm : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m → ∀ x : H0,
    ‖R z x‖ ≤ (2 * m - z)⁻¹ * ‖x‖
  /-- Analytic source curve `w̄(ζ)` (`[Goel223]` Prop 5.1, Eq. (7.3)) evaluated at `ζ = -κ² = z²/4 - m²`,
  and analytic background `h_an(z)`. -/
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
  /-- Below-threshold amplitude `J_0(z)` satisfying Eq. (7.3) (`[Goel223]` Prop 5.1). -/
  J0 : ℝ → ℝ
  hJ0_eq_res : ∀ z : ℝ, 2 * m - r_s < z → z < 2 * m →
    J0 z = h_an z + (inner ℂ (wBar (z ^ 2 / 4 - m ^ 2)) (R z (wBar (z ^ 2 / 4 - m ^ 2)))).re
  /-- Far-field `L²` norm `vFar(z, ρ) = ‖1_{|r| ≥ ρ} v_z‖` and Green-function far-field `L²` norm
  `gFar(z, ρ) = ‖1_{|r| ≥ ρ} g_κ‖`, with near-field `gNear(z, ρ) = ‖1_{|r| < ρ} g_κ‖` obeying
  `gFar² + gNear² = greenNormSq d_sp κ` and the textbook Green-function local bound
  (`gNear² ≤ C_g ρ / κ²` in 1D, `gNear² ≤ C_g ρ² (1 + (log(1/κ))²)`) so `gFar / √greenNormSq → 1`
  is PROVED in `Sec7Sharp.lean`! -/
  vFar : ℝ → ℝ → ℝ
  gFar : ℝ → ℝ → ℝ
  gNear : ℝ → ℝ → ℝ
  hvFar_nonneg : ∀ z ρ : ℝ, 0 ≤ vFar z ρ
  hgFar_nonneg : ∀ z ρ : ℝ, 0 ≤ gFar z ρ
  hgNear_nonneg : ∀ z ρ : ℝ, 0 ≤ gNear z ρ
  hg_pythag : ∀ z ρ : ℝ, 2 * m - r_s < z → z < 2 * m → 1 ≤ ρ →
    (gFar z ρ) ^ 2 + (gNear z ρ) ^ 2 = greenNormSq d_sp (relKappa m z)
  C_gNear : ℝ
  hC_gNear : 0 ≤ C_gNear
  hgNear_bound : ∀ z ρ : ℝ, 2 * m - r_s < z → z < 2 * m → 1 ≤ ρ →
    if d_sp = 1 then (gNear z ρ) ^ 2 ≤ C_gNear * ρ / (relKappa m z) ^ 2
    else (gNear z ρ) ^ 2 ≤ C_gNear * ρ ^ 2 * (1 + (Real.log (1 / relKappa m z)) ^ 2)
  /-- Far-field reduction estimate (Lemma 7.4, `[Goel223]` Lem 6.1 + `[PartTwo]` Lem 3.1 + (H2)). -/
  C_far : ℝ
  hC_far : 0 ≤ C_far
  C_far1 : ℝ
  hC_far1 : 0 ≤ C_far1
  hfar_est : ∀ (z ρ : ℝ), 2 * m - r_s < z → z < 2 * m → 1 ≤ ρ →
    |vFar z ρ - (Real.exp (-2 * t0 * m) / (4 * m)) * |J0 z| * gFar z ρ| ≤
      C_far + C_far1 * ρ⁻¹ * ‖R z (wBar (z ^ 2 / 4 - m ^ 2))‖
  /-- Loose-family data constructed from `w_L = ‖u_z‖₀⁻¹ ∫ h_L(a) e^{-ia·P} (H-z)⁻¹ w̄(-κ²) da`
  at `L = 1/κ(z)` (`[PartTwo]` Sec 6 + `[PartK]` Thm II.8.1 uniqueness), whenever `‖u_z‖₀ → ∞`. -/
  looseOfBlowup : Tendsto (fun z : ℝ => ‖R z (wBar (z ^ 2 / 4 - m ^ 2))‖) (𝓝[<] (2 * m)) atTop →
    LooseFamilyData H
  hloose_N0 : ∀ h : Tendsto (fun z : ℝ => ‖R z (wBar (z ^ 2 / 4 - m ^ 2))‖) (𝓝[<] (2 * m)) atTop,
    (looseOfBlowup h).N0 = (Z ^ 2 / (4 * m ^ 2)) * Real.exp (-4 * t0 * m)
  hloose_norm : ∀ h : Tendsto (fun z : ℝ => ‖R z (wBar (z ^ 2 / 4 - m ^ 2))‖) (𝓝[<] (2 * m)) atTop,
    Tendsto (fun z : ℝ => ‖(looseOfBlowup h).w (1 / relKappa m z)‖ ^ 2) (𝓝[<] (2 * m)) (𝓝 1)
  hloose_fiber : ∀ (h : Tendsto (fun z : ℝ => ‖R z (wBar (z ^ 2 / 4 - m ^ 2))‖) (𝓝[<] (2 * m)) atTop)
    (ρ : ℝ), 1 ≤ ρ →
    Tendsto
      (fun z : ℝ =>
        (inner ℂ ((looseOfBlowup h).w (1 / relKappa m z))
          ((looseOfBlowup h).Vu ρ (1 / relKappa m z))).re -
        (1 / (2 * (looseOfBlowup h).N0)) *
          (vFar z ρ / ‖R z (wBar (z ^ 2 / 4 - m ^ 2))‖) ^ 2)
      (𝓝[<] (2 * m)) (𝓝 0)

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

/-- The source resolvent vector `u_z = (H_0 - z)⁻¹ w̄(-κ²)` of Section 7.1, Eq. (7.3). -/
noncomputable def SharpLimitInputs.uVec {d_sp : ℕ} {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : SharpLimitInputs d_sp H H0) (z : ℝ) : H0 :=
  S.R z (S.wBar (z ^ 2 / 4 - S.m ^ 2))

/-- The source resolvent norm `‖u_z‖₀ = ‖(H_0 - z)⁻¹ w̄(-κ²)‖`. -/
noncomputable def SharpLimitInputs.uNorm {d_sp : ℕ} {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : SharpLimitInputs d_sp H H0) (z : ℝ) : ℝ :=
  ‖S.uVec z‖

/-- Project `SharpLimitInputs` onto its standalone `ResolventSourceInputs` (Section 7.1). -/
def SharpLimitInputs.toResolventSource {d_sp : ℕ} {H H0 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : SharpLimitInputs d_sp H H0) : ResolventSourceInputs H0 where
  m := S.m
  hm := S.hm
  r_s := S.r_s
  hr_s := S.hr_s
  hr_s_lt := S.hr_s_lt
  R := S.R
  hR_id := S.hR_id
  hR_symm := S.hR_symm
  hR_pos := S.hR_pos
  hR_norm := S.hR_norm
  wBar := S.wBar
  wBar' := S.wBar'
  h_an := S.h_an
  h_an' := S.h_an'
  C_w := S.C_w
  hC_w := S.hC_w
  hwBar_deriv := S.hwBar_deriv
  hh_an_deriv := S.hh_an_deriv
  J0 := S.J0
  hJ0_eq_res := S.hJ0_eq_res

/-! ## 7. Combined Paper System Bundles for the Three Main Theorems -/

/-- Complete inputs for Theorem 1.2 (3D `φ⁴` and 3D Ising universal hard-disk law):
combines `Slow3DInputs` (Section 6) and `SharpLimitInputs 2 H H0` (Section 7) sharing `m, Z, J_0`. -/
structure HardDisk3DSystem (H H0 : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0] where
  slow : Slow3DInputs
  sharp : SharpLimitInputs 2 H H0
  hm_eq : sharp.m = slow.m
  hZ_eq : sharp.Z = slow.Z
  hJ0_eq : sharp.J0 = slow.J0

/-- Complete inputs for Theorem 1.3 (2D `φ⁴` scattering & `s(k) → -1` in `L²` mean):
combines `TwoDimInputs` (Section 5) and `SharpLimitInputs 1 H H0` (Section 7) sharing `m, Z, J_0`. -/
structure TwoDimFullSystem (H H0 : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0] where
  twod : TwoDimInputs
  sharp : SharpLimitInputs 1 H H0
  hm_eq : sharp.m = twod.m
  hZ_eq : sharp.Z = twod.Z
  hJ0_eq : sharp.J0 = twod.J0

end HardDiskScattering
