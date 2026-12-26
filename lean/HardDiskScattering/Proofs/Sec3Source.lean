-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core

@[expose] public section

namespace HardDiskScattering.Proofs

open Filter Topology

/-! ## Section 3: Two Distant Smeared Fields Create Two Particles (Proposition 3.1) -/

/-- Step 1 (Non-stationary phase gradient lower bound):
If `K₁ ⊆ D₁` and `K₂ ⊆ D₂` are compact velocity sets separated from the complements of `D₁, D₂`
by margin `δ > 0` and contained in balls of radius `R`, then for every `τ > 0`,
`(v₁, v₂) ∈ K₁ × K₂`, and `(x₁, x₂) ∉ τ D₁ × τ D₂`, the phase gradient `(x₁ - τ v₁, x₂ - τ v₂)`
satisfies `‖x₁ - τ v₁‖ + ‖x₂ - τ v₂‖ ≥ c' (τ + ‖x₁‖ + ‖x₂‖)` with `c' = δ / (1 + 2 R + δ)`. -/
theorem phase_gradient_lower_bound {d : ℕ} {D₁ D₂ K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hsep₁ : ∀ v ∈ K₁, ∀ y, y ∉ D₁ → δ ≤ ‖y - v‖)
    (hsep₂ : ∀ v ∈ K₂, ∀ y, y ∉ D₂ → δ ≤ ‖y - v‖)
    (hbdd₁ : ∀ v ∈ K₁, ‖v‖ ≤ R) (hbdd₂ : ∀ v ∈ K₂, ‖v‖ ≤ R)
    {τ : ℝ} (hτ : 0 < τ)
    {v₁ v₂ x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hv₁ : v₁ ∈ K₁) (hv₂ : v₂ ∈ K₂)
    (hout : ¬ (τ⁻¹ • x₁ ∈ D₁ ∧ τ⁻¹ • x₂ ∈ D₂)) :
    (δ / (1 + 2 * R + δ)) * (τ + ‖x₁‖ + ‖x₂‖) ≤ ‖x₁ - τ • v₁‖ + ‖x₂ - τ • v₂‖ := by
  have hden : 0 < 1 + 2 * R + δ := by linarith
  have hgrad_tau : δ * τ ≤ ‖x₁ - τ • v₁‖ + ‖x₂ - τ • v₂‖ := by
    have hnot : τ⁻¹ • x₁ ∉ D₁ ∨ τ⁻¹ • x₂ ∉ D₂ := not_and_or.mp hout
    rcases hnot with h1 | h2
    · have hsep := hsep₁ v₁ hv₁ (τ⁻¹ • x₁) h1
      have hscale : ‖x₁ - τ • v₁‖ = τ * ‖τ⁻¹ • x₁ - v₁‖ := by
        have hrew : x₁ - τ • v₁ = τ • (τ⁻¹ • x₁ - v₁) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
        rw [hrew, norm_smul, Real.norm_of_nonneg hτ.le]
      nlinarith [norm_nonneg (x₂ - τ • v₂)]
    · have hsep := hsep₂ v₂ hv₂ (τ⁻¹ • x₂) h2
      have hscale : ‖x₂ - τ • v₂‖ = τ * ‖τ⁻¹ • x₂ - v₂‖ := by
        have hrew : x₂ - τ • v₂ = τ • (τ⁻¹ • x₂ - v₂) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
        rw [hrew, norm_smul, Real.norm_of_nonneg hτ.le]
      nlinarith [norm_nonneg (x₁ - τ • v₁)]
  have hx1 : ‖x₁‖ ≤ ‖x₁ - τ • v₁‖ + τ * R := by
    have htri : ‖x₁‖ ≤ ‖x₁ - τ • v₁‖ + ‖τ • v₁‖ := by
      simpa using norm_add_le (x₁ - τ • v₁) (τ • v₁)
    rw [norm_smul, Real.norm_of_nonneg hτ.le] at htri
    nlinarith [hbdd₁ v₁ hv₁]
  have hx2 : ‖x₂‖ ≤ ‖x₂ - τ • v₂‖ + τ * R := by
    have htri : ‖x₂‖ ≤ ‖x₂ - τ • v₂‖ + ‖τ • v₂‖ := by
      simpa using norm_add_le (x₂ - τ • v₂) (τ • v₂)
    rw [norm_smul, Real.norm_of_nonneg hτ.le] at htri
    nlinarith [hbdd₂ v₂ hv₂]
  have hsum : τ + ‖x₁‖ + ‖x₂‖ ≤ (1 + 2 * R) * τ + (‖x₁ - τ • v₁‖ + ‖x₂ - τ • v₂‖) := by
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

/-- Step 3 (Two-odd-particle energy threshold):
If `H₁ ≥ m`, `H₂ ≥ m`, and `H₁ + H₂ < m + mSharp`, then both `H₁ < mSharp` and `H₂ < mSharp`,
so any odd particle spectrum having no points in `(m, mSharp)` forces `M₁ = M₂ = m`. -/
lemma odd_pair_mass_pin {m mSharp H₁ H₂ M₁ M₂ : ℝ}
    (hH₁ : m ≤ H₁) (hH₂ : m ≤ H₂) (hsum : H₁ + H₂ < m + mSharp)
    (hM₁_ge : m ≤ M₁) (hM₁_le : M₁ ≤ H₁)
    (hM₂_ge : m ≤ M₂) (hM₂_le : M₂ ≤ H₂)
    (hgap : ∀ s : ℝ, m < s → s < mSharp → False) :
    M₁ = m ∧ M₂ = m := by
  have h1 : M₁ < mSharp := by linarith
  have h2 : M₂ < mSharp := by linarith
  constructor
  · by_contra hne
    exact hgap M₁ (lt_of_le_of_ne hM₁_ge (Ne.symm hne)) h1
  · by_contra hne
    exact hgap M₂ (lt_of_le_of_ne hM₂_ge (Ne.symm hne)) h2

/-- Proposition 3.1 (`src12:limit`), positive-time limit (`τ → +∞`) for Gevrey cutoffs. -/
lemma prop_3_1_limit_pos_gevrey {H ΓH : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ΓH] [InnerProductSpace ℂ ΓH] [CompleteSpace ΓH]
    (S : SourceLimitInputs H ΓH) (s : ℝ) (η : S.Eta) (f : S.Prof) (hη : S.isGevrey η) :
    Tendsto (fun τ : ℝ => S.evolvedVec s η f τ) atTop (𝓝 (S.Ω_plus (S.asymptState s η f))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 := Metric.tendsto_atTop.mp (S.hstep2_H2 s η f hη) (ε / 4) (by linarith)
  have h3 := Metric.tendsto_atTop.mp (S.hstep3_intertwine s η f hη) (ε / 4) (by linarith)
  have h4 := Metric.tendsto_atTop.mp (S.hstep4_compare s η f hη) (ε / 4) (by linarith)
  have h5 := Metric.tendsto_atTop.mp (S.hstep4_lem520 s η f hη) (ε / 4) (by linarith)
  rcases h2 with ⟨N2, hN2⟩
  rcases h3 with ⟨N3, hN3⟩
  rcases h4 with ⟨N4, hN4⟩
  rcases h5 with ⟨N5, hN5⟩
  refine ⟨max (max N2 N3) (max N4 N5), fun τ hτ => ?_⟩
  have hτ2 : N2 ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ
  have hτ3 : N3 ≤ τ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hτ
  have hτ4 : N4 ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ
  have hτ5 : N5 ≤ τ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ
  have d2 : ‖S.evolvedVec s η f τ - S.rawProdVec s η f τ‖ < ε / 4 := by
    have := hN2 τ hτ2
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  have d3 : ‖S.rawProdVec s η f τ - S.energyVec s η f τ‖ < ε / 4 := by
    have := hN3 τ hτ3
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  have d4 : ‖S.energyVec s η f τ - S.largeProdVec s η f τ‖ < ε / 4 := by
    have := hN4 τ hτ4
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  have d5 : ‖S.largeProdVec s η f τ - S.Ω_plus (S.asymptState s η f)‖ < ε / 4 := by
    simpa [dist_eq_norm] using hN5 τ hτ5
  rw [dist_eq_norm]
  have htri1 :
      ‖S.evolvedVec s η f τ - S.Ω_plus (S.asymptState s η f)‖ ≤
        ‖S.evolvedVec s η f τ - S.rawProdVec s η f τ‖ +
        ‖S.rawProdVec s η f τ - S.energyVec s η f τ‖ +
        ‖S.energyVec s η f τ - S.largeProdVec s η f τ‖ +
        ‖S.largeProdVec s η f τ - S.Ω_plus (S.asymptState s η f)‖ := by
    have := norm_add_le (S.evolvedVec s η f τ - S.rawProdVec s η f τ)
                        (S.rawProdVec s η f τ - S.Ω_plus (S.asymptState s η f))
    have := norm_add_le (S.rawProdVec s η f τ - S.energyVec s η f τ)
                        (S.energyVec s η f τ - S.Ω_plus (S.asymptState s η f))
    have := norm_add_le (S.energyVec s η f τ - S.largeProdVec s η f τ)
                        (S.largeProdVec s η f τ - S.Ω_plus (S.asymptState s η f))
    simp only [sub_add_sub_cancel] at *
    linarith
  linarith

/-- Proposition 3.1 (`src12:limit`): for EVERY continuous compactly supported `η` on `(0, m+mSharp)`
and smooth separate-velocity profile `f`, `e^{iτH} η(H) Y_s(e^{-iτ(ω₁+ω₂)} f)` converges to
`Ω_+ I(k)` as `τ → +∞` and to `Ω_- I(k)` as `τ → -∞`. -/
theorem prop_3_1_source_limit {H ΓH : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ΓH] [InnerProductSpace ℂ ΓH] [CompleteSpace ΓH]
    (S : SourceLimitInputs H ΓH) (s : ℝ) (η : S.Eta) (f : S.Prof) :
    Tendsto (fun τ : ℝ => S.evolvedVec s η f τ) atTop (𝓝 (S.Ω_plus (S.asymptState s η f))) ∧
    Tendsto (fun τ : ℝ => S.evolvedVec s η f τ) atBot (𝓝 (S.Ω_minus (S.asymptState s η f))) := by
  have hpos : ∀ (η0 : S.Eta) (f0 : S.Prof),
      Tendsto (fun τ : ℝ => S.evolvedVec s η0 f0 τ) atTop
        (𝓝 (S.Ω_plus (S.asymptState s η0 f0))) := by
    intro η0 f0
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (3 * (S.C_unif s f0 + 1))
    have hδ : 0 < δ := div_pos hε (by linarith [S.hC_unif s f0])
    rcases S.heta_dense η0 δ hδ with ⟨η', hη'G, hη'd⟩
    have hlim := Metric.tendsto_atTop.mp (prop_3_1_limit_pos_gevrey S s η' f0 hη'G) (ε / 3) (by linarith)
    rcases hlim with ⟨N, hN⟩
    refine ⟨N, fun τ hτ => ?_⟩
    rw [dist_eq_norm]
    have h1 := S.hevolved_lip s η0 η' f0 τ
    have h2 : ‖S.evolvedVec s η' f0 τ - S.Ω_plus (S.asymptState s η' f0)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN τ hτ
    have h3 : ‖S.Ω_plus (S.asymptState s η' f0) - S.Ω_plus (S.asymptState s η0 f0)‖ ≤
        S.C_unif s f0 * S.etaNorm (S.etaSub η0 η') := by
      rw [norm_sub_rev]
      exact S.hasympt_lip s η0 η' f0
    have hCδ : S.C_unif s f0 * S.etaNorm (S.etaSub η0 η') < ε / 3 := by
      have hmul : S.C_unif s f0 * S.etaNorm (S.etaSub η0 η') ≤ S.C_unif s f0 * δ := by
        exact mul_le_mul_of_nonneg_left hη'd.le (S.hC_unif s f0)
      have hlt : S.C_unif s f0 * δ < ε / 3 := by
        dsimp [δ]
        have hpos1 : 0 < S.C_unif s f0 + 1 := by linarith [S.hC_unif s f0]
        rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
        nlinarith [S.hC_unif s f0]
      exact lt_of_le_of_lt hmul hlt
    have htri :
        ‖S.evolvedVec s η0 f0 τ - S.Ω_plus (S.asymptState s η0 f0)‖ ≤
          ‖S.evolvedVec s η0 f0 τ - S.evolvedVec s η' f0 τ‖ +
          ‖S.evolvedVec s η' f0 τ - S.Ω_plus (S.asymptState s η' f0)‖ +
          ‖S.Ω_plus (S.asymptState s η' f0) - S.Ω_plus (S.asymptState s η0 f0)‖ := by
      have := norm_add_le (S.evolvedVec s η0 f0 τ - S.evolvedVec s η' f0 τ)
                          (S.evolvedVec s η' f0 τ - S.Ω_plus (S.asymptState s η0 f0))
      have := norm_add_le (S.evolvedVec s η' f0 τ - S.Ω_plus (S.asymptState s η' f0))
                          (S.Ω_plus (S.asymptState s η' f0) - S.Ω_plus (S.asymptState s η0 f0))
      simp only [sub_add_sub_cancel] at *
      linarith
    linarith
  constructor
  · exact hpos η f
  · -- Negative times via antiunitary conjugation `Θ` (`Ω_- = Θ Ω_+ Θ`).
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim := Metric.tendsto_atTop.mp (hpos (S.etaConj η) (S.profNat f)) ε hε
    rcases hlim with ⟨N, hN⟩
    rw [Filter.eventually_atBot]
    refine ⟨-N, fun τ hτ => ?_⟩
    have hneg : N ≤ -τ := by linarith
    have hd := hN (-τ) hneg
    rw [dist_eq_norm] at hd ⊢
    have heq :
        ‖S.evolvedVec s η f τ - S.Ω_minus (S.asymptState s η f)‖ =
        ‖S.evolvedVec s (S.etaConj η) (S.profNat f) (-τ) -
          S.Ω_plus (S.asymptState s (S.etaConj η) (S.profNat f))‖ := by
      rw [← S.hΘ_H_dist, S.hΘ_intertwine, S.hΘ_H_inv, S.hΘ_asympt]
      have hτ' : τ = -(-τ) := by ring
      conv_lhs => rw [hτ', S.hΘ_evolved]
    rw [heq]
    exact hd

end HardDiskScattering.Proofs
