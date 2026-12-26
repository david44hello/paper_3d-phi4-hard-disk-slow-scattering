-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
import HardDiskScattering.Proofs.Integrals
import HardDiskScattering.Proofs.Sec2Decay
import HardDiskScattering.Proofs.Sec3Source
import HardDiskScattering.Proofs.Sec4Scatter3D
import HardDiskScattering.Proofs.Sec5TwoDim
import HardDiskScattering.Proofs.Sec6Slow3D
import HardDiskScattering.Proofs.Sec7Sharp

@[expose] public section

namespace HardDiskScattering

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Unconditional Analytic and Geometric Theorems (No Input Structures) -/

/-- **Unconditional 1D and 2D Green-function squared `L²` norm integrals (Eq. (7.5)):**
For every `κ > 0`, `(2π)⁻¹ ∫_ℝ (k² + κ²)⁻² dk = 1 / (4 κ³)` and
`(2π)⁻² ∫_{ℝ²} (‖k‖² + κ²)⁻² dk = 1 / (4 π κ²)`. Proved unconditionally from Mathlib. -/
theorem integral_green_norm_sq {κ : ℝ} (hκ : 0 < κ) :
    (2 * Real.pi)⁻¹ * ∫ k : ℝ, ((k ^ 2 + κ ^ 2) ^ 2)⁻¹ = greenNormSq 1 κ ∧
    (2 * Real.pi)⁻¹ ^ 2 * ∫ k : Vec2, ((‖k‖ ^ 2 + κ ^ 2) ^ 2)⁻¹ = greenNormSq 2 κ :=
  ⟨Proofs.integral_1d_green_norm_sq hκ, Proofs.integral_2d_green_norm_sq hκ⟩

/-- **Unconditional exact 3D Yukawa bubble integral (Section 6):**
For every `m > 0` and `0 < z < 2m`,
`∫_{ℝ³} exp(z x₀ - 2 m ‖x‖) / ‖x‖² dx = (2 π / z) log((2 m + z) / (2 m - z))`.
Proved unconditionally from Mathlib. -/
theorem yukawa_bubble_3d_exact {m z : ℝ} (hm : 0 < m) (hz0 : 0 < z) (hz2 : z < 2 * m) :
    yukawaBubble3D m z = (2 * Real.pi / z) * Real.log ((2 * m + z) / (2 * m - z)) :=
  Proofs.yukawaBubble3D_eq hm hz0 hz2

/-- **Unconditional exact 2D Feynman-parameter bubble integral (Section 5.3 Step 5):**
For every `m > 0` and `0 < z < 2m`,
`(1 / (4 π)) ∫_0^1 (m² - t (1 - t) z²)⁻¹ dt = (1 / (2 π z κ)) arctan(z / (2 κ))`.
Proved unconditionally from Mathlib. -/
theorem bubble_2d_exact {m z : ℝ} (hm : 0 < m) (hz0 : 0 < z) (hz2 : z < 2 * m) :
    bubble2DExact m z =
      (1 / (2 * Real.pi * z * relKappa m z)) * Real.arctan (z / (2 * relKappa m z)) :=
  Proofs.bubble2DExact_eq hm hz0 hz2

/-- **Unconditional 3D compactness geometric convergence margin (Section 4):**
For every `m > 0`, `2m < mBar`, `0 < z < 2m`, and unit `e ∈ ℝ²`, there exists `ε > 0` such that
every 4-point configuration `x : Fin 4 → Vec3` admits an ordered unit projection `(u, t)` with
`∑ q_i · x_i - (mBar (g₁ + g₃) + 2 m g₂) ≤ -ε diam4 x`. Proved unconditionally from Mathlib. -/
theorem geometric_margin_3d {m mBar z : ℝ} {e : Vec2}
    (hm : 0 < m) (hmBar : 2 * m < mBar) (hz0 : 0 < z) (hz2 : z < 2 * m) (he : ‖e‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Fin 4 → Vec3,
        ∃ (u : Vec3) (t : Fin 4 → ℝ),
          IsProjOrder x u t ∧
          (∑ i : Fin 4, inner ℝ (scatMomenta3D m z e i) (x i)) -
            (mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * m * (t 2 - t 1)) ≤
            -(ε * diam4 x) := by
  have hqp := Proofs.scatMomenta3D_props hm hz0 hz2 he
  exact Proofs.lem_4_1_geometric_margin hm hmBar hqp.1 hqp.2.1 hqp.2.2.1 hqp.2.2.2.1 hqp.2.2.2.2

/-! ## Main Theorems (Section 1, Conditional on Typed Input Structures) -/

/-- **Theorem 1.1 (`thm:scatter`, conditional deduction for abstract `Scattering3DInputs H`):**
Given `S : Scattering3DInputs H` (where `Packet`, `freeInner`, `scatInner`, `inRegion`,
antipodal orthogonality `hdisjoint_orth`, and the vanishing reduction `hGoel223_vanish` are
fields of `S`), for every nonempty open set `I ⊆ (2m, 2m + ε₀)`, every `rP > 0`, and every two
open sets `U, V ⊆ ℝ²` meeting `UnitCircle2`, there exist `f, g : S.Packet` in `I, rP, U` and
`I, rP, V` with `S.scatInner g f ≠ S.freeInner g f`, and if `DisjointModAntipodal U V` then
`S.freeInner g f = 0` and `S.scatInner g f ≠ 0`. -/
theorem thm_1_1_scatter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Scattering3DInputs H) :
    ∀ (I : Set ℝ) (rP : ℝ) (U V : Set Vec2),
      IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * S.strict.m) (2 * S.strict.m + S.ε₀) →
      0 < rP →
      IsOpen U → (U ∩ UnitCircle2).Nonempty →
      IsOpen V → (V ∩ UnitCircle2).Nonempty →
      ∃ f g : S.Packet,
        S.inRegion I rP U f ∧ S.inRegion I rP V g ∧
        S.scatInner g f ≠ S.freeInner g f ∧
        (DisjointModAntipodal U V → S.freeInner g f = 0 ∧ S.scatInner g f ≠ 0) :=
  Proofs.thm_1_1_scattering_3d S

/-- **Theorem 1.2 (`thm:slow3`, conditional deduction for `HardDisk3DSystem H H0`):**
Given `Sys : HardDisk3DSystem H H0` (pairing `Slow3DInputs` and `SharpLimitInputs 2 H H0` with shared
`m, Z, J0`, where `c_lam ≥ 0` is a nonnegative real parameter), the logarithmically weighted mean
satisfies `lim_{κ → 0⁺} scat3DMean Sys.slow.s0 κ = π² / 2`.
(Both threshold positivity of `-J_0(2m - τ)` and a.e. non-vanishing of `J_0_bv` are proved in Section 6.) -/
theorem thm_1_2_slow3 {H H0 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (Sys : HardDisk3DSystem H H0) :
    Tendsto (scat3DMean Sys.slow.s0) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 2)) :=
  Proofs.thm_7_1_sharp_3d Sys

/-- **Theorem 1.3 (`thm:linel`, conditional deduction for `TwoDimFullSystem H H0`):**
Given `Sys : TwoDimFullSystem H H0` (pairing `TwoDimInputs` and `SharpLimitInputs 1 H H0` with shared
`m, Z, J0`):
(1) for every `ε > 0`, `{k ∈ (0, ε) | Sys.twod.s k ≠ 1}` has strictly positive Lebesgue measure;
(2) `lim_{ε → 0⁺} scat2DMean Sys.twod.s ε = 0`. -/
theorem thm_1_3_linel {H H0 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (Sys : TwoDimFullSystem H H0) :
    (∀ ε : ℝ, 0 < ε → 0 < volume {k : ℝ | k ∈ Set.Ioo (0 : ℝ) ε ∧ Sys.twod.s k ≠ 1}) ∧
    Tendsto (scat2DMean Sys.twod.s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨Proofs.thm_5_1_scattering_2d Sys.twod, Proofs.thm_7_1_sharp_2d Sys⟩

/-! ## Section 2: Decay in Time (Lemmas 2.1–2.2, Proposition 2.3) -/

/-- **Lemma 2.1 (`mass12:above`, single-vector spectral decay and covariance bound):**
Given `I : DecayInputs d_sp H` (whose fields include the spectral representation `hjVec_spec` for
the distinguished vector `I.jVec` and the reflection identity `hcovJ_refl`), `‖I.semigroup t I.jVec‖
≤ exp(-I.mBar * t) * ‖I.jVec‖` for all `t ≥ 0`, and there exists `C ≥ 0` such that
`|I.covJ x y| ≤ C * exp(-I.mBar * ‖x - y‖)` for all `x, y`. -/
theorem lem_2_1_above {d_sp : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (I : DecayInputs d_sp H) :
    (∀ t : ℝ, 0 ≤ t → ‖I.semigroup t I.jVec‖ ≤ Real.exp (-(I.mBar * t)) * ‖I.jVec‖) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : EuclideanSpace ℝ (Fin (d_sp + 1)),
        |I.covJ x y| ≤ C * Real.exp (-(I.mBar * ‖x - y‖))) :=
  ⟨fun _ ht => Proofs.lem_2_1_above_norm I ht, Proofs.lem_2_1_above I⟩

/-- **Lemma 2.2 (`mass12:slabs`, inductive chain factorization):**
Given `M : MarkovSlabData H` (encoding the base case `hstep_zero` and one-step recursion
`hstep_succ`), for every `n : ℕ`, real gaps `gaps`, bounded linear operators `B`, and vectors
`u, v : H`, `M.slabExpect n gaps B u v = inner ℂ u (slabChainOp M.semigroup n gaps B v)`. -/
theorem lem_2_2_slabs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : MarkovSlabData H) :
    ∀ (n : ℕ) (gaps : Fin (n + 1) → ℝ) (B : Fin n → (H →L[ℂ] H)) (u v : H),
      M.slabExpect n gaps B u v = inner ℂ u (slabChainOp M.semigroup n gaps B v) :=
  Proofs.lem_2_2_slabs M

/-- **Proposition 2.3 (`mass12:gap`, Product gap via clipping optimization):**
Given `I : DecayInputs d_sp H` (whose fields include the clipping error `hE4_clip_err` and the
clipped Markov slab bounds `hMarkov_no_g2`, `hMarkov_with_g2`), there exists `C ≥ 0` independent of
the line direction such that for every 4-point configuration `x` and ordered projection `(u, t)`,
`|I.U_j x| ≤ C (1 + diam4 x)² exp(-I.mBar (g₁ + g₃) - 2 I.m g₂)`, and in particular
`|I.U_j x| ≤ C (1 + diam4 x)² exp(-2 I.m diam4 x)`. -/
theorem prop_2_3_gap {d_sp : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (I : DecayInputs d_sp H) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)))
         (u : EuclideanSpace ℝ (Fin (d_sp + 1))) (t : Fin 4 → ℝ),
        IsProjOrder x u t →
        |I.U_j x| ≤
          C * (1 + diam4 x) ^ 2 *
            Real.exp (-(I.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * I.m * (t 2 - t 1)))) ∧
      (∀ x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)),
        |I.U_j x| ≤ C * (1 + diam4 x) ^ 2 * Real.exp (-(2 * I.m * diam4 x))) :=
  Proofs.prop_2_3_product_gap I

/-! ## Section 3: Two Distant Smeared Fields (Proposition 3.1) -/

/-- **Proposition 3.1 (`src12:limit`, density extension and time-reversal deduction):**
Given `S : SourceLimitInputs H ΓH` (whose fields record Steps 2–4 on the dense subclass `isGevrey`
for `τ → +∞`, Lipschitz bounds, and isometric involution `Θ_H`), for every `s : ℝ`, `η : S.Eta`,
and `f : S.Prof`, `S.evolvedVec s η f τ` tends to `S.Ω_plus (S.asymptState s η f)` as `τ → +∞`
and to `S.Ω_minus (S.asymptState s η f)` as `τ → -∞`. -/
theorem prop_3_1_limit {H ΓH : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ΓH] [InnerProductSpace ℂ ΓH] [CompleteSpace ΓH]
    (S : SourceLimitInputs H ΓH) (s : ℝ) (η : S.Eta) (f : S.Prof) :
    Tendsto (fun τ : ℝ => S.evolvedVec s η f τ) atTop (𝓝 (S.Ω_plus (S.asymptState s η f))) ∧
    Tendsto (fun τ : ℝ => S.evolvedVec s η f τ) atBot (𝓝 (S.Ω_minus (S.asymptState s η f))) :=
  Proofs.prop_3_1_source_limit S s η f

/-! ## Section 4: Strict Sign Below Threshold (Proposition 4.1) -/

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
  have hqp := Proofs.scatMomenta3D_props S.hm hz0 hz2 he
  exact ⟨Proofs.lem_4_1_geometric_margin S.hm S.hmBar_lo hqp.1 hqp.2.1 hqp.2.2.1 hqp.2.2.2.1 hqp.2.2.2.2,
    Proofs.prop_4_1_strict_sign S hz0 hz2 he⟩

/-! ## Section 5: Two-Dimensional Theory (Theorems 5.1 & 5.2) -/

/-- **Theorem 5.1 (`line12:main`, positive-measure `s(k) ≠ 1` consequence):**
Given `T : TwoDimInputs` (including `hstrict_2d` and `hGoel223_2d_vanish`), for every `ε > 0`,
`{k ∈ (0, ε) | T.s k ≠ 1}` has strictly positive Lebesgue measure.
(The wave-packet formulation on a given energy interval is not stated here.) -/
theorem thm_5_1_line_main (T : TwoDimInputs) :
    ∀ ε : ℝ, 0 < ε →
      0 < volume {k : ℝ | k ∈ Set.Ioo (0 : ℝ) ε ∧ T.s k ≠ 1} :=
  Proofs.thm_5_1_scattering_2d T

/-- **Theorem 5.2 (`line12:threshold`, threshold Poisson mean bound):**
Given `T : TwoDimInputs` (including the 2D Proposition 4.1 strict bound `hstrict_2d` and step-5
bubble estimate `hB2D_asymp` on `(2m - δ₀, 2m)`, the Theorem 5.1 vanishing reduction
`hGoel223_2d_vanish` — required by `TwoDimInputs` though unused in this proof — and Eq. (5.7)
before folding `hPoisson_halfdisk_2d`), there exist `C, δ > 0` such that for all `0 < κ < δ`,
`poissonMean2D T.s δ κ ≤ C * κ`. -/
theorem thm_5_2_line_threshold (T : TwoDimInputs) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ κ : ℝ, 0 < κ → κ < δ → poissonMean2D T.s δ κ ≤ C * κ :=
  Proofs.thm_5_2_threshold_2d T

/-! ## Section 6: Slow Particles in 3D — First Bounds (Proposition 6.1) -/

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
        scat3DMean S.s0 κ ≤ Real.pi ^ 2 / 2 + ε :=
  Proofs.prop_6_1_slow3_bounds S

/-! ## Section 7: Sharp Slow-Scattering Limits (Theorem 7.1, Lemmas 7.2–7.4, Prop 7.5, Lem 7.6, Cor 7.7) -/

/-- **Theorem 7.1 (`shp12:main`, parts (i) and (ii)):**
(i) Given `Sys3 : HardDisk3DSystem H H0`, `scat3DMean → π² / 2`.
(ii) Given `Sys2 : TwoDimFullSystem H H0`, `scat2DMean → 0`. -/
theorem thm_7_1_shp_main {H H0 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (Sys3 : HardDisk3DSystem H H0)
    (Sys2 : TwoDimFullSystem H H0) :
    Tendsto (scat3DMean Sys3.slow.s0) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 2)) ∧
    Tendsto (scat2DMean Sys2.twod.s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨Proofs.thm_7_1_sharp_3d Sys3, Proofs.thm_7_1_sharp_2d Sys2⟩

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
    Tendsto S.uNorm (𝓝[<] (2 * S.m)) atTop :=
  ⟨fun _ hz1 hz2 => Proofs.lem_7_2b_J0_hasDeriv S hz1 hz2,
   (Proofs.lem_7_2c_u0Norm_mono_and_diff S).1,
   (Proofs.lem_7_2c_u0Norm_mono_and_diff S).2,
   Proofs.lem_7_2_source S hJ0_tendsto hJ0_lower⟩

/-- **Lemma 7.3 (`shp12:pairs`, geometric-mean pair-cumulant decay step):**
Given `P : PairCumulantData d_sp` (any function `P.U_psi` obeying the three crossed pairing
bounds), `|P.U_psi x| ≤ P.C_pair * exp(-(P.m / 3) * diam4 x)` for all `x`.
(This is the geometric-mean decay step of the proof of Lemma 7.3; the full bilinear form
estimates of Lemma 7.3(i)–(ii) are not stated here.) -/
theorem lem_7_3_pairs {d_sp : ℕ} (P : PairCumulantData d_sp)
    (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1))) :
    |P.U_psi x| ≤ P.C_pair * Real.exp (-(P.m / 3) * diam4 x) :=
  Proofs.lem_7_3_pair_cumulant_decay P x

/-- **Section 7 Green-function norms and threshold ODE (Eqs. (7.5), (7.15), and Step 3 of Thm 7.1):**
Given `S : SharpLimitInputs d_sp H H0` (whose field `hfar_est` records the far-field norm estimate
of Lemma 7.4) with `S.J0 → 0` and `-S.J0 ≥ c * relKappa S.m`:
(1) the 1D and 2D Green-function squared `L²` norms equal `1 / (4 κ³)` and `1 / (4 π κ²)` for
every `κ > 0` (also exported unconditionally as `integral_green_norm_sq`);
(2) `uNorm² / ((J0² / (8 Z²)) * greenNormSq) → 1` (Eq. (7.15));
(3) `(deriv J0 / J0²) / (greenNormSq / (8 Z²)) → 1` as `z ↑ 2m`. -/
theorem lem_7_4_far {d_sp : ℕ} {H H0 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (S : SharpLimitInputs d_sp H H0)
    (hJ0_tendsto : Tendsto S.J0 (𝓝[<] (2 * S.m)) (𝓝 0))
    (hJ0_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (z : ℝ) in 𝓝[<] (2 * S.m), c * relKappa S.m z ≤ -S.J0 z) :
    (∀ κ : ℝ, 0 < κ →
      (2 * Real.pi)⁻¹ * ∫ k : ℝ, ((k ^ 2 + κ ^ 2) ^ 2)⁻¹ = greenNormSq 1 κ ∧
      (2 * Real.pi)⁻¹ ^ 2 * ∫ k : Vec2, ((‖k‖ ^ 2 + κ ^ 2) ^ 2)⁻¹ = greenNormSq 2 κ) ∧
    Tendsto
      (fun z : ℝ =>
        (S.uNorm z) ^ 2 / (((S.J0 z) ^ 2 / (8 * S.Z ^ 2)) * greenNormSq d_sp (relKappa S.m z)))
      (𝓝[<] (2 * S.m)) (𝓝 1) ∧
    Tendsto
      (fun z : ℝ =>
        (deriv S.J0 z / (S.J0 z) ^ 2) / (greenNormSq d_sp (relKappa S.m z) / (8 * S.Z ^ 2)))
      (𝓝[<] (2 * S.m)) (𝓝 1) :=
  ⟨fun _ hκ => ⟨Proofs.integral_1d_green_norm_sq hκ, Proofs.integral_2d_green_norm_sq hκ⟩,
   Proofs.lem_7_4_threshold_ode S hJ0_tendsto hJ0_lower⟩

/-- **Proposition 7.5 (`shp12:loose`, final remainder-norm deduction):**
Given `D : LooseFamilyData H` (encoding the splitting-tower estimates `hsplit_approx`, `hW1_bound`,
`hW2_back`, `hV2f_perp`, `hw_rem_bdd` for a family `D.w`), there exists `ε_fun : ℝ → ℝ` (which may
depend on `D`) with `0 ≤ ε_fun ρ`, `ε_fun → 0` as `ρ → ∞`, and for every `ρ ≥ 1` and `δ > 0`,
eventually as `L → ∞`, `‖D.w L - D.Vu ρ L‖² ≤ ε_fun ρ + δ`. -/
theorem prop_7_5_loose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : LooseFamilyData H) :
    ∃ ε_fun : ℝ → ℝ,
      (∀ ρ : ℝ, 0 ≤ ε_fun ρ) ∧
      Tendsto ε_fun atTop (𝓝 0) ∧
      (∀ ρ : ℝ, 1 ≤ ρ → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ (L : ℝ) in atTop, ‖D.w L - D.Vu ρ L‖ ^ 2 ≤ ε_fun ρ + δ) :=
  Proofs.prop_7_5_loose D

/-- **Lemma 7.6 (`shp12:back`, geometric scale-error summation step):**
Given `B : BackTowerData` (nonnegative errors `B.stepErr k ≤ B.C_err * (B.scales k)^(-1/3)` over
scales doubling at each step from `B.L_star ≥ 1`), for every `N : ℕ`,
`∑ k < N, B.stepErr k ≤ (B.C_err / (1 - 2^{-1/3})) * B.L_star^{-1/3}`.
(This is the geometric-sum step at the end of the proof of Lemma 7.6; the operator reconstruction
`W₂⁺ b = V₂ f + O(L_*^{-1/3})` itself is not stated here.) -/
theorem lem_7_6_back (B : BackTowerData) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.range N, B.stepErr k) ≤
        (B.C_err / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))) * B.L_star ^ (-(1 / 3 : ℝ)) :=
  Proofs.lem_7_6_back_tower B

/-- **Corollary 7.7 (`shp12:ising`, `c_lam = 0` specialization of `thm_1_2_slow3`):**
Given `Sys : HardDisk3DSystem H H0` with `Sys.slow.c_lam = 0`,
`lim_{κ → 0⁺} scat3DMean Sys.slow.s0 κ = π² / 2`.
(Verifying that the 3D Ising scaling limit instantiates `HardDisk3DSystem` is not formalized here.) -/
theorem cor_7_7_ising {H H0 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (Sys : HardDisk3DSystem H H0)
    (hising : Sys.slow.c_lam = 0) :
    Tendsto (scat3DMean Sys.slow.s0) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 2)) :=
  Proofs.cor_7_7_ising_3d Sys hising

end HardDiskScattering
