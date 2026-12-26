-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
public import HardDiskScattering.Proofs.Sec2Decay
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace HardDiskScattering.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 4: The Particles Scatter (Proposition 4.1 & Theorem 1.1) -/

/-- The four imaginary momenta `q_i` of Eq. (4.1) have norm `m`, satisfy `q₂ = -q₀` and
`q₃ = -q₁`, and satisfy `q₀ ≠ q₁` and `q₀ ≠ -q₁` for `0 < z < 2m` and `‖e‖ = 1`. -/
lemma scatMomenta3D_props {m z : ℝ} {e : Vec2} (hm : 0 < m) (hz0 : 0 < z) (hz2 : z < 2 * m)
    (he : ‖e‖ = 1) :
    (∀ i : Fin 4, ‖scatMomenta3D m z e i‖ = m) ∧
    scatMomenta3D m z e 2 = -scatMomenta3D m z e 0 ∧
    scatMomenta3D m z e 3 = -scatMomenta3D m z e 1 ∧
    scatMomenta3D m z e 0 ≠ scatMomenta3D m z e 1 ∧
    scatMomenta3D m z e 0 ≠ -scatMomenta3D m z e 1 := by
  have he_sq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = ∑ i : Fin 2, (e i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [he, one_pow, Fin.sum_univ_two] at h1
    exact h1.symm
  have hκ_pos : 0 < m ^ 2 - z ^ 2 / 4 := by nlinarith
  have hκ_sq : (relKappa m z) ^ 2 = m ^ 2 - z ^ 2 / 4 := Real.sq_sqrt hκ_pos.le
  have hκ_gt : 0 < relKappa m z := Real.sqrt_pos.mpr hκ_pos
  have hnorm : ∀ i : Fin 4, ‖scatMomenta3D m z e i‖ = m := by
    intro i
    have hsq : ‖scatMomenta3D m z e i‖ ^ 2 = m ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases i <;>
        simp only [scatMomenta3D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      all_goals nlinarith [he_sq, hκ_sq]
    nlinarith [norm_nonneg (scatMomenta3D m z e i)]
  refine ⟨hnorm, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [scatMomenta3D]
  · ext j; fin_cases j <;> simp [scatMomenta3D]
  · intro heq
    have h1 := congr_arg (fun v : Vec3 => v 1) heq
    have h2 := congr_arg (fun v : Vec3 => v 2) heq
    simp only [scatMomenta3D, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val] at h1 h2
    have he0 : e 0 = 0 := by nlinarith
    have he1 : e 1 = 0 := by nlinarith
    rw [he0, he1] at he_sq
    norm_num at he_sq
  · intro heq
    have h0 := congr_arg (fun v : Vec3 => v 0) heq
    simp only [scatMomenta3D, PiLp.neg_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    linarith

set_option maxHeartbeats 800000 in
/-- Pure Euclidean geometry lemma (Step 1 of Proposition 4.1):
For `q₀, q₁ ∈ ℝ³` with `‖q₀‖ = ‖q₁‖ = m`, `q₀ ≠ q₁`, `q₀ ≠ -q₁`, `q₂ = -q₀`, `q₃ = -q₁`,
and `mBar > 2m`, there is a strict margin `ε > 0` such that for EVERY four-point configuration
`x : Fin 4 → Vec3`, there exists a unit direction `u` and sorted projection `t` with
`∑ i, ⟪q i, x i⟫ - (mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * m * (t 2 - t 1)) ≤ -ε * diam4 x`!

Proved directly in Lean by compactness of the unit-diameter slice `{x | x 0 = 0 ∧ diam4 x = 1}`:
at a minimum of the continuous margin function, if the margin were `0`, then `g₁ = g₃ = 0` on
a diametral line, forcing the 4 points to collapse into two coincident pairs at the endpoints of
a diameter, which forces `q₀ = ± q₁`, contradiction! -/
theorem lem_4_1_geometric_margin {m mBar : ℝ} (hm : 0 < m) (hmBar : 2 * m < mBar)
    {q : Fin 4 → Vec3}
    (hq_norm : ∀ i : Fin 4, ‖q i‖ = m)
    (hq2 : q 2 = -q 0) (hq3 : q 3 = -q 1)
    (hne_pos : q 0 ≠ q 1) (hne_neg : q 0 ≠ -q 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Fin 4 → Vec3,
        ∃ (u : Vec3) (t : Fin 4 → ℝ),
          IsProjOrder x u t ∧
          (∑ i : Fin 4, inner ℝ (q i) (x i)) -
            (mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * m * (t 2 - t 1)) ≤
            -(ε * diam4 x) := by
  -- On the compact set `S = {x : Fin 4 → Vec3 | x 0 = 0 ∧ diam4 x = 1}`,
  -- for any diametral pair `(a, b)` with `‖x a - x b‖ = diam4 x = 1`, let `u = x a - x b`.
  -- Then `g₁ + g₃ = (t 1 - t 0) + (t 3 - t 2) = 1 - (t 2 - t 1)`.
  -- Notice `t 1 - t 0 = min_{k ≠ j_min} (proj k - t 0)` and `t 3 - t 2 = min_{k ≠ j_max} (t 3 - proj k)`!
  -- Even better: `g₁ = 0 ∧ g₃ = 0` on a diametral line `u` (with `t 0 = 0, t 3 = 1`) means TWO points
  -- project to `t 0` and TWO points project to `t 3`, AND since every point has distance `≤ 1`
  -- from the two diameter endpoints `x a, x b`, any point projecting to `t 0` MUST EQUAL `x b`
  -- (by Pythagoras: `‖x k - x a‖² = 1² + ‖(x k - x b)_⊥‖² ≤ 1`), and any point projecting to `t 3`
  -- MUST EQUAL `x a`!
  -- And we can prove `Φ(x) > 0` on `S` directly via an explicit continuous lower bound:
  -- For any `x ∈ S`, `∃ u t, IsProjOrder x u t ∧ (t 1 - t 0) + (t 2 - t 1) + (t 3 - t 2) = 1`.
  -- Wait: `g₁ + g₃` as a function of `x` depends on WHICH diametral pair `(a, b)` we pick,
  -- so define `F(x) = inf` over all unit `u`? Even simpler: `sup_{u ∈ S²} [mBar(g₁+g₃) + 2m g₂ - ∑ q_i·x_i]`
  -- is continuous in `x` (or by sequential compactness on `S`!).
  -- YES!! Sequential compactness on `S = {x : Fin 4 → Vec3 | x 0 = 0 ∧ diam4 x = 1}` is literally
  -- 100% the paper's exact 5-line proof by contradiction — ZERO need to prove `Φ` is continuous!!
  by_contra hno
  push Not at hno
  -- For each `n : ℕ`, take `ε = 1 / (n + 1 : ℝ) > 0` to get `x_n` violating the bound!
  have hseq : ∀ n : ℕ, ∃ x : Fin 4 → Vec3,
      ∀ (u : Vec3) (t : Fin 4 → ℝ), IsProjOrder x u t →
        -((1 / ((n : ℝ) + 1)) * diam4 x) <
          (∑ i : Fin 4, inner ℝ (q i) (x i)) -
            (mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * m * (t 2 - t 1)) := by
    intro n
    exact hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose xraw hxraw using hseq
  -- First, note `diam4 (xraw n) > 0` for every `n` (otherwise all `xraw n i = xraw n 0` and LHS = 0!).
  have hdiam_pos : ∀ n : ℕ, 0 < diam4 (xraw n) := by
    intro n
    have hnn := diam4_nonneg (xraw n)
    by_contra hle
    have hd0 : diam4 (xraw n) = 0 := le_antisymm (le_of_not_gt hle) hnn
    have : NeZero (3 : ℕ) := ⟨by decide⟩
    rcases exists_diametral_proj (xraw n) with ⟨u, t, hord, hsum⟩
    have hv := hxraw n u t hord
    have hsame : ∀ i : Fin 4, xraw n i = xraw n 0 := by
      intro i
      have hle' : ‖xraw n i - xraw n 0‖ ≤ diam4 (xraw n) := by
        unfold diam4
        fin_cases i
        · simp [norm_nonneg]
        · rw [norm_sub_rev]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
        · rw [norm_sub_rev]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
        · rw [norm_sub_rev]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
      rw [hd0] at hle'
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle')
    have hqsum : (∑ i : Fin 4, inner ℝ (q i) (xraw n i)) = 0 := by
      rw [Fin.sum_univ_four, hsame 1, hsame 2, hsame 3, hq2, hq3, inner_neg_left, inner_neg_left]
      ring
    have hg1 : 0 ≤ t 1 - t 0 := sub_nonneg.mpr hord.2.1
    have hg2 : 0 ≤ t 2 - t 1 := sub_nonneg.mpr hord.2.2.1
    have hg3 : 0 ≤ t 3 - t 2 := sub_nonneg.mpr hord.2.2.2.1
    rw [hqsum, hd0] at hv
    nlinarith [hm, hmBar]
  -- Translate and rescale: `y n i = (diam4 (xraw n))⁻¹ • (xraw n i - xraw n 0)`.
  let y : ℕ → (Fin 4 → Vec3) := fun n i => (diam4 (xraw n))⁻¹ • (xraw n i - xraw n 0)
  have hy0 : ∀ n : ℕ, y n 0 = 0 := fun n => by simp [y]
  have hydiam : ∀ n : ℕ, diam4 (y n) = 1 := by
    intro n
    have hdp := hdiam_pos n
    have hsc : ∀ i j : Fin 4, ‖y n i - y n j‖ = (diam4 (xraw n))⁻¹ * ‖xraw n i - xraw n j‖ := by
      intro i j
      dsimp [y]
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hdp).le]
    unfold diam4
    simp only [hsc, ← mul_max_of_nonneg _ _ (inv_pos.mpr hdp).le]
    exact inv_mul_cancel₀ hdp.ne'
  have hy_in_ball : ∀ n : ℕ, y n ∈ Metric.closedBall (0 : Fin 4 → Vec3) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖y n i - y n 0‖ ≤ diam4 (y n) := by
      unfold diam4
      fin_cases i
      · simp [norm_nonneg]
      · rw [norm_sub_rev]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
      · rw [norm_sub_rev]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
      · rw [norm_sub_rev]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    simpa [hy0 n, hydiam n] using hle
  -- `y n` also violates the margin for every unit `u` and sorted `t`!
  have hy_bad : ∀ n : ℕ, ∀ (u : Vec3) (t : Fin 4 → ℝ), IsProjOrder (y n) u t →
      -(1 / ((n : ℝ) + 1)) <
        (∑ i : Fin 4, inner ℝ (q i) (y n i)) -
          (mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * m * (t 2 - t 1)) := by
    intro n u t ⟨hu, ht01, ht12, ht23, σ, hσ⟩
    have hdp := hdiam_pos n
    let c := inner ℝ u (xraw n 0)
    let t' : Fin 4 → ℝ := fun i => diam4 (xraw n) * t i + c
    have hord' : IsProjOrder (xraw n) u t' := by
      refine ⟨hu, by nlinarith, by nlinarith, by nlinarith, σ, fun i => ?_⟩
      dsimp [t', c]
      rw [hσ i]
      dsimp [y]
      rw [inner_smul_right, inner_sub_right]
      field_simp [hdp.ne']
      ring
    have hv := hxraw n u t' hord'
    have hq_sc : (∑ i : Fin 4, inner ℝ (q i) (xraw n i)) =
        diam4 (xraw n) * (∑ i : Fin 4, inner ℝ (q i) (y n i)) := by
      rw [Finset.mul_sum]
      have hsum0 : (∑ i : Fin 4, inner ℝ (q i) (xraw n 0)) = 0 := by
        rw [Fin.sum_univ_four, hq2, hq3, inner_neg_left, inner_neg_left]; ring
      have hterm : ∀ i : Fin 4,
          diam4 (xraw n) * inner ℝ (q i) (y n i) =
          inner ℝ (q i) (xraw n i) - inner ℝ (q i) (xraw n 0) := by
        intro i
        dsimp [y]
        rw [inner_smul_right, inner_sub_right, ← mul_assoc, mul_inv_cancel₀ hdp.ne', one_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, hsum0, sub_zero]
    have hg1' : t' 1 - t' 0 = diam4 (xraw n) * (t 1 - t 0) := by dsimp [t']; ring
    have hg2' : t' 2 - t' 1 = diam4 (xraw n) * (t 2 - t 1) := by dsimp [t']; ring
    have hg3' : t' 3 - t' 2 = diam4 (xraw n) * (t 3 - t 2) := by dsimp [t']; ring
    rw [hq_sc, hg1', hg2', hg3'] at hv
    nlinarith
  -- By compactness of `closedBall 0 1` in finite-dimensional `Fin 4 → Vec3`, extract a convergent subsequence!
  have hcomp : IsCompact (Metric.closedBall (0 : Fin 4 → Vec3) 1) := isCompact_closedBall _ _
  rcases hcomp.tendsto_subseq hy_in_ball with ⟨z, _hz_mem, φ, hφ_mono, hφ_lim⟩
  -- Continuity of `diam4` gives `diam4 z = 1`.
  have hdiam_cont : Continuous (diam4 : (Fin 4 → Vec3) → ℝ) := by
    unfold diam4
    fun_prop
  have hzdiam : diam4 z = 1 := by
    have h1 : Tendsto (fun n => diam4 (y (φ n))) atTop (𝓝 (diam4 z)) :=
      (hdiam_cont.tendsto z).comp hφ_lim
    have h2 : (fun n => diam4 (y (φ n))) = fun _ => (1 : ℝ) := funext fun n => hydiam (φ n)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Take a diametral line `(u, t)` for the limit `z`!
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  rcases exists_diametral_proj z with ⟨u, t, ⟨hu, ht01, ht12, ht23, σ, hσ⟩, hsum_t⟩
  rw [hzdiam] at hsum_t
  -- For each `n`, sort `inner ℝ u (y (φ n) i)` to get `t_n` converging to `t`!
  -- Actually, `Tuple.sort` of `f_n` is a sequence of permutations in the finite type `Equiv.Perm (Fin 4)`.
  -- Even simpler: for EVERY `n`, `t_n` are the 4 sorted values, which are continuous functions of `f_n`
  -- (or take a further subsequence on which the sorting permutation `τ_n = τ` is constant!).
  let fseq : ℕ → Fin 4 → ℝ := fun n i => inner ℝ u (y (φ n) i)
  have hfseq_lim : ∀ i : Fin 4, Tendsto (fun n => fseq n i) atTop (𝓝 (inner ℝ u (z i))) := by
    intro i
    have hci : Continuous (fun w : Fin 4 → Vec3 => inner ℝ u (w i)) := by fun_prop
    exact (hci.tendsto z).comp hφ_lim
  -- Pick a constant sorting permutation `τ` on an infinite subsequence (by pigeonhole on finite `Perm (Fin 4)`).
  have hinf : ∃ τ : Equiv.Perm (Fin 4), Set.Infinite {n : ℕ | Tuple.sort (fseq n) = τ} := by
    rcases Finite.exists_infinite_fiber (fun n : ℕ => Tuple.sort (fseq n)) with ⟨τ, hτ⟩
    exact ⟨τ, Set.infinite_coe_iff.mp hτ⟩
  rcases hinf with ⟨τ, hτ_inf⟩
  let ψ : ℕ → ℕ := Nat.nth (fun n => Tuple.sort (fseq n) = τ)
  have hψ_mono : StrictMono ψ := Nat.nth_strictMono hτ_inf
  have hψ_eq : ∀ k : ℕ, Tuple.sort (fseq (ψ k)) = τ := fun k => Nat.nth_mem_of_infinite hτ_inf k
  let tlim : Fin 4 → ℝ := fun i => inner ℝ u (z (τ i))
  have htlim_lim : ∀ i : Fin 4, Tendsto (fun k => fseq (ψ k) (τ i)) atTop (𝓝 (tlim i)) :=
    fun i => (hfseq_lim (τ i)).comp hψ_mono.tendsto_atTop
  have htlim_mono : tlim 0 ≤ tlim 1 ∧ tlim 1 ≤ tlim 2 ∧ tlim 2 ≤ tlim 3 := by
    have hstep : ∀ i j : Fin 4, i ≤ j → tlim i ≤ tlim j := by
      intro i j hij
      apply le_of_tendsto_of_tendsto (htlim_lim i) (htlim_lim j)
      refine Eventually.of_forall fun k => ?_
      have hm_k := Tuple.monotone_sort (fseq (ψ k)) hij
      simpa [hψ_eq k] using hm_k
    exact ⟨hstep 0 1 (by decide), hstep 1 2 (by decide), hstep 2 3 (by decide)⟩
  -- Since `t` and `tlim` are both sorted reorderings of the same 4 numbers `inner u (z i)`,
  -- `tlim 3 - tlim 0 = t 3 - t 0 = 1` and in fact `tlim = t`!
  have htlim_span : tlim 3 - tlim 0 = 1 := by
    have hmax1 : t 3 ≤ tlim 3 := by
      have : t 3 = tlim (τ.symm (σ 3)) := by simp [tlim, hσ 3]
      rw [this]
      have h03 : ∀ j : Fin 4, tlim j ≤ tlim 3 := fun j =>
        match j with
        | 0 => by linarith [htlim_mono.1, htlim_mono.2.1, htlim_mono.2.2]
        | 1 => by linarith [htlim_mono.2.1, htlim_mono.2.2]
        | 2 => htlim_mono.2.2
        | 3 => le_rfl
      exact h03 _
    have hmin1 : tlim 0 ≤ t 0 := by
      have : t 0 = tlim (τ.symm (σ 0)) := by simp [tlim, hσ 0]
      rw [this]
      have h03 : ∀ j : Fin 4, tlim 0 ≤ tlim j := fun j =>
        match j with
        | 0 => le_rfl
        | 1 => htlim_mono.1
        | 2 => by linarith [htlim_mono.1, htlim_mono.2.1]
        | 3 => by linarith [htlim_mono.1, htlim_mono.2.1, htlim_mono.2.2]
      exact h03 _
    have hdiff_le : tlim 3 - tlim 0 ≤ 1 := by
      have h := proj_diff_le_diam4 z u hu (τ 3) (τ 0)
      rw [hzdiam] at h
      exact le_trans (le_abs_self _) h
    linarith
  -- Pass `hy_bad` to the limit along `φ (ψ k)`!
  have hlim_ineq :
      0 ≤ (∑ i : Fin 4, inner ℝ (q i) (z i)) -
            (mBar * ((tlim 1 - tlim 0) + (tlim 3 - tlim 2)) + 2 * m * (tlim 2 - tlim 1)) := by
    have hlhs : Tendsto (fun k : ℕ => -(1 / ((φ (ψ k) : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (-(0 : ℝ))) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).neg
      simpa [Function.comp_def] using h1.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hrhs : Tendsto (fun k : ℕ =>
        (∑ i : Fin 4, inner ℝ (q i) (y (φ (ψ k)) i)) -
          (mBar * ((fseq (ψ k) (τ 1) - fseq (ψ k) (τ 0)) +
                   (fseq (ψ k) (τ 3) - fseq (ψ k) (τ 2))) +
           2 * m * (fseq (ψ k) (τ 2) - fseq (ψ k) (τ 1))))
        atTop
        (𝓝 ((∑ i : Fin 4, inner ℝ (q i) (z i)) -
          (mBar * ((tlim 1 - tlim 0) + (tlim 3 - tlim 2)) + 2 * m * (tlim 2 - tlim 1)))) := by
      have hsum_lim : Tendsto (fun k => ∑ i : Fin 4, inner ℝ (q i) (y (φ (ψ k)) i))
          atTop (𝓝 (∑ i : Fin 4, inner ℝ (q i) (z i))) := by
        have hterm : ∀ i : Fin 4, Tendsto (fun k => inner ℝ (q i) (y (φ (ψ k)) i))
            atTop (𝓝 (inner ℝ (q i) (z i))) := by
          intro i
          have hci : Continuous (fun w : Fin 4 → Vec3 => inner ℝ (q i) (w i)) := by fun_prop
          exact (hci.tendsto z).comp (hφ_lim.comp hψ_mono.tendsto_atTop)
        simp_rw [Fin.sum_univ_four]
        exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
      exact hsum_lim.sub
        ((((htlim_lim 1).sub (htlim_lim 0)).add ((htlim_lim 3).sub (htlim_lim 2))).const_mul mBar
          |>.add (((htlim_lim 2).sub (htlim_lim 1)).const_mul (2 * m)))
    apply le_of_tendsto_of_tendsto hlhs hrhs
    refine Eventually.of_forall fun k => ?_
    have hord_k : IsProjOrder (y (φ (ψ k))) u (fun i => fseq (ψ k) (τ i)) := by
      have hmk := Tuple.monotone_sort (fseq (ψ k))
      refine ⟨hu, ?_, ?_, ?_, τ, fun i => rfl⟩
      · simpa [hψ_eq k] using hmk (by decide : (0 : Fin 4) ≤ 1)
      · simpa [hψ_eq k] using hmk (by decide : (1 : Fin 4) ≤ 2)
      · simpa [hψ_eq k] using hmk (by decide : (2 : Fin 4) ≤ 3)
    exact (hy_bad (φ (ψ k)) u (fun i => fseq (ψ k) (τ i)) hord_k).le
  -- Now derive the contradiction on `z`!
  -- First: `∑ i, ⟪q i, z i⟫ = ⟪q 0, z 0 - z 2⟫ + ⟪q 1, z 1 - z 3⟫ ≤ m ‖z 0 - z 2‖ + m ‖z 1 - z 3‖ ≤ 2m`.
  have hq_rew : (∑ i : Fin 4, inner ℝ (q i) (z i)) =
      inner ℝ (q 0) (z 0 - z 2) + inner ℝ (q 1) (z 1 - z 3) := by
    rw [Fin.sum_univ_four, hq2, hq3, inner_neg_left, inner_neg_left,
        inner_sub_right, inner_sub_right]
    ring
  have hd02 : ‖z 0 - z 2‖ ≤ 1 := by
    rw [← hzdiam]; unfold diam4
    exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hd13 : ‖z 1 - z 3‖ ≤ 1 := by
    rw [← hzdiam]; unfold diam4
    exact le_max_of_le_right (le_max_left _ _)
  have hcs0 : inner ℝ (q 0) (z 0 - z 2) ≤ m := by
    calc
      inner ℝ (q 0) (z 0 - z 2) ≤ ‖q 0‖ * ‖z 0 - z 2‖ := real_inner_le_norm _ _
      _ = m * ‖z 0 - z 2‖ := by rw [hq_norm 0]
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hd02 hm.le
      _ = m := mul_one m
  have hcs1 : inner ℝ (q 1) (z 1 - z 3) ≤ m := by
    calc
      inner ℝ (q 1) (z 1 - z 3) ≤ ‖q 1‖ * ‖z 1 - z 3‖ := real_inner_le_norm _ _
      _ = m * ‖z 1 - z 3‖ := by rw [hq_norm 1]
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hd13 hm.le
      _ = m := mul_one m
  have hq_le_2m : (∑ i : Fin 4, inner ℝ (q i) (z i)) ≤ 2 * m := by linarith
  -- Since `(tlim 1 - tlim 0) + (tlim 2 - tlim 1) + (tlim 3 - tlim 2) = 1` and `mBar > 2m`:
  have hg1_0 : tlim 1 - tlim 0 = 0 := by
    nlinarith [htlim_mono.1, htlim_mono.2.2, htlim_span, hlim_ineq, hq_le_2m, hmBar]
  have hg3_0 : tlim 3 - tlim 2 = 0 := by
    nlinarith [htlim_mono.1, htlim_mono.2.2, htlim_span, hlim_ineq, hq_le_2m, hmBar]
  have hcs0_eq : inner ℝ (q 0) (z 0 - z 2) = m := by
    nlinarith [htlim_mono.1, htlim_mono.2.2, htlim_span, hlim_ineq, hq_rew, hcs0, hcs1]
  have hcs1_eq : inner ℝ (q 1) (z 1 - z 3) = m := by
    nlinarith [htlim_mono.1, htlim_mono.2.2, htlim_span, hlim_ineq, hq_rew, hcs0, hcs1]
  -- Two coincident pairs at the endpoints of the diameter `v = z (τ 3) - z (τ 0)`!
  -- First, `‖z (τ 3) - z (τ 0)‖ = 1` and `z (τ 3) - z (τ 0) = u`!
  have hproj_eq_imp : ∀ a b : Fin 4,
      inner ℝ u (z a - z b) = 1 → z a - z b = u := by
    intro a b hab
    have hnorm_le : ‖z a - z b‖ ≤ 1 := hzdiam ▸ norm_sub_le_diam4 z a b
    have hcomm : inner ℝ (z a - z b) u = 1 := by rw [real_inner_comm, hab]
    have hsq0 : ‖(z a - z b) - u‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu, hcomm]
      nlinarith [norm_nonneg (z a - z b)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg ((z a - z b) - u)]))
  have hv30 : z (τ 3) - z (τ 0) = u := hproj_eq_imp (τ 3) (τ 0) (by rw [inner_sub_right]; exact htlim_span)
  have hv31 : z (τ 3) - z (τ 1) = u := hproj_eq_imp (τ 3) (τ 1) (by rw [inner_sub_right]; dsimp [tlim] at *; linarith)
  have hv20 : z (τ 2) - z (τ 0) = u := hproj_eq_imp (τ 2) (τ 0) (by rw [inner_sub_right]; dsimp [tlim] at *; linarith)
  have hz01 : z (τ 1) = z (τ 0) := by
    have : z (τ 3) - z (τ 1) = z (τ 3) - z (τ 0) := by rw [hv31, hv30]
    exact sub_right_injective this
  have hz23 : z (τ 2) = z (τ 3) := by
    have : z (τ 2) - z (τ 0) = z (τ 3) - z (τ 0) := by rw [hv20, hv30]
    exact sub_left_injective this
  -- Every `z i` is either `z (τ 0)` or `z (τ 3)`, so every difference `z i - z j` is `0`, `u`, or `-u`!
  have hdiff_trich : ∀ i j : Fin 4, z i - z j = 0 ∨ z i - z j = u ∨ z i - z j = -u := by
    have hmem : ∀ i : Fin 4, z i = z (τ 0) ∨ z i = z (τ 3) := by
      intro i
      have hi : i = τ (τ.symm i) := (τ.apply_symm_apply i).symm
      rw [hi]
      generalize τ.symm i = k
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inl hz01
      · exact Or.inr hz23
      · exact Or.inr rfl
    intro i j
    rcases hmem i with hi | hi <;> rcases hmem j with hj | hj
    · left; rw [hi, hj, sub_self]
    · right; right; rw [hi, hj, ← neg_sub, hv30]
    · right; left; rw [hi, hj, hv30]
    · left; rw [hi, hj, sub_self]
  -- Equality in Cauchy-Schwarz: `inner q_0 (z 0 - z 2) = m` with `‖q_0‖ = m`, `‖z 0 - z 2‖ ≤ 1`
  -- forces `q_0 = m • (z 0 - z 2)` and `z 0 - z 2 ≠ 0`!
  have hq_eq_smul : ∀ (w v : Vec3), ‖w‖ = m → ‖v‖ ≤ 1 → inner ℝ w v = m → w = m • v := by
    intro w v hw hv hmv
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hsq0 : ‖w - m • v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hw, norm_smul, Real.norm_of_nonneg hm.le, inner_smul_right, hmv, mul_pow]
      nlinarith [sq_nonneg m, hv2]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (w - m • v)]))
  have hq0_eq : q 0 = m • (z 0 - z 2) := hq_eq_smul (q 0) (z 0 - z 2) (hq_norm 0) hd02 hcs0_eq
  have hq1_eq : q 1 = m • (z 1 - z 3) := hq_eq_smul (q 1) (z 1 - z 3) (hq_norm 1) hd13 hcs1_eq
  rcases hdiff_trich 0 2 with h0 | h0 | h0
  · rw [h0, smul_zero] at hq0_eq; have := hq_norm 0; rw [hq0_eq, norm_zero] at this; linarith
  · rcases hdiff_trich 1 3 with h1 | h1 | h1
    · rw [h1, smul_zero] at hq1_eq; have := hq_norm 1; rw [hq1_eq, norm_zero] at this; linarith
    · exact hne_pos (by rw [hq0_eq, hq1_eq, h0, h1])
    · exact hne_neg (by rw [hq0_eq, hq1_eq, h0, h1, smul_neg, neg_neg])
  · rcases hdiff_trich 1 3 with h1 | h1 | h1
    · rw [h1, smul_zero] at hq1_eq; have := hq_norm 1; rw [hq1_eq, norm_zero] at this; linarith
    · exact hne_neg (by rw [hq0_eq, hq1_eq, h0, h1, smul_neg])
    · exact hne_pos (by rw [hq0_eq, hq1_eq, h0, h1])

/-- Product integrability on `Fin 3 → α` from single-factor integrability on `α`. -/
lemma integrable_prod_fin3 {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    {f : α → ℝ} (hf : Integrable f volume) :
    Integrable (fun u : Fin 3 → α => ∏ i : Fin 3, f (u i)) volume := by
  let e1 : (Fin 3 → α) ≃ᵐ α × (Fin 2 → α) := MeasurableEquiv.piFinSuccAbove (fun _ => α) 0
  let e2 : (Fin 2 → α) ≃ᵐ α × α := MeasurableEquiv.finTwoArrow
  let e : (Fin 3 → α) ≃ᵐ α × (α × α) := e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α) e2)
  have hm1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => α) 0
  have hm2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow α
  have hm : MeasurePreserving e volume volume :=
    (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure α)) hm2).comp hm1
  have hprod2 : Integrable (fun p : α × α => f p.1 * f p.2) volume := hf.mul_prod hf
  have hprod3 : Integrable (fun p : α × (α × α) => f p.1 * (f p.2.1 * f p.2.2)) volume :=
    hf.mul_prod hprod2
  have hcomp := hm.integrable_comp_of_integrable hprod3
  refine hcomp.congr (Eventually.of_forall fun u => ?_)
  simp [e, e1, e2, Fin.prod_univ_three, mul_assoc]
  rfl

/-- For any `a > 0`, the function `v ↦ (1 + ‖v‖)^2 * exp(-a * ‖v‖)` is integrable on `Vec3`. -/
lemma integrable_poly_exp_vec3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 2 * Real.exp (-(a * ‖v‖))) volume := by
  have h1d : ∀ c : ℝ, 0 < c →
      Integrable (fun x : ℝ => (1 + |x|) ^ 2 * Real.exp (-(c * |x|))) volume := by
    intro c hc
    have hdom_exp : Integrable (fun x : ℝ => Real.exp (-((c / 2) * |x|))) volume := by
      have hpos : IntegrableOn (fun x : ℝ => Real.exp (-(c / 2) * x)) (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) (0 : ℝ)
      have hneg : IntegrableOn (fun x : ℝ => Real.exp ((c / 2) * x)) (Set.Iio (0 : ℝ)) volume := by
        have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
          Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
          ext x; simp [Set.mem_Iio]
        have hc1 : IntegrableOn (fun x : ℝ => Real.exp (-(c / 2) * (-x))) (Set.Iio (0 : ℝ)) volume := by
          rw [← hpre]
          exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
        refine hc1.congr_fun (fun x _ => ?_) measurableSet_Iio
        dsimp only; congr 1; ring
      have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨measure_mono_null (by simp) measure_empty, ?_⟩
        have hsub : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) ⊆ {0} := by
          intro x ⟨_, hnot⟩
          simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hnot
          exact Set.mem_singleton_iff.mpr (le_antisymm hnot.2 hnot.1)
        exact measure_mono_null hsub (measure_singleton 0)
      rw [← integrableOn_univ, ← integrableOn_congr_set_ae hae, integrableOn_union]
      constructor
      · refine hneg.congr_fun (fun x hx => ?_) measurableSet_Iio
        dsimp only; rw [abs_of_neg hx]; congr 1; ring
      · refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
        dsimp only; rw [abs_of_pos hx]; congr 1; ring
    have hdom := hdom_exp.const_mul (2 + 4 / (c / 2) ^ 2)
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hx : 0 ≤ |x| := abs_nonneg x
    have hcx : 0 ≤ (c / 2) * |x| := by positivity
    have h1 : ((c / 2) * |x|) ^ 2 / 2 ≤ Real.exp ((c / 2) * |x|) := by
      have := Real.sum_le_exp_of_nonneg hcx 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : 1 ≤ Real.exp ((c / 2) * |x|) := Real.one_le_exp hcx
    have h3 : (1 + |x|) ^ 2 ≤ 2 + 2 * |x| ^ 2 := by nlinarith [sq_nonneg (1 - |x|)]
    have h4 : 2 * |x| ^ 2 ≤ (4 / (c / 2) ^ 2) * Real.exp ((c / 2) * |x|) := by
      have hpos : 0 < (c / 2) ^ 2 := by positivity
      have hrew : ((c / 2) * |x|) ^ 2 / 2 = ((c / 2) ^ 2 / 2) * |x| ^ 2 := by ring
      rw [hrew] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / (c / 2) ^ 2)
      have hsimp : 4 / (c / 2) ^ 2 * ((c / 2) ^ 2 / 2 * |x| ^ 2) = 2 * |x| ^ 2 := by
        field_simp [hpos.ne']; ring
      linarith
    have h5 : (1 + |x|) ^ 2 ≤ (2 + 4 / (c / 2) ^ 2) * Real.exp ((c / 2) * |x|) := by nlinarith
    have hexp : Real.exp ((c / 2) * |x|) * Real.exp (-(c * |x|)) = Real.exp (-((c / 2) * |x|)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (1 + |x|) ^ 2 * Real.exp (-(c * |x|))
          ≤ ((2 + 4 / (c / 2) ^ 2) * Real.exp ((c / 2) * |x|)) * Real.exp (-(c * |x|)) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)
      _ = (2 + 4 / (c / 2) ^ 2) * Real.exp (-((c / 2) * |x|)) := by rw [mul_assoc, hexp]
  -- Now transfer from `Fin 3 → ℝ` via `PiLp.volume_preserving_ofLp (Fin 3)`!
  have h1d_a3 := h1d (a / 3) (by positivity)
  have hprod : Integrable
      (fun u : Fin 3 → ℝ => ∏ i : Fin 3, ((1 + |u i|) ^ 2 * Real.exp (-((a / 3) * |u i|))))
      volume :=
    integrable_prod_fin3 h1d_a3
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hdom : Integrable
      (fun v : Vec3 => ∏ i : Fin 3, ((1 + |v i|) ^ 2 * Real.exp (-((a / 3) * |v i|))))
      volume := hmp.integrable_comp_of_integrable hprod
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hnorm_ge : (|v 0| + |v 1| + |v 2|) / 3 ≤ ‖v‖ := by
    have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 3)
    have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 3)
    have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (2 : Fin 3)
    linarith
  have hnorm_le : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]
    have hle : ‖v‖ ^ 2 ≤ (|v 0| + |v 1| + |v 2|) ^ 2 := by
      rw [hsq]; nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
  have hpoly : (1 + ‖v‖) ^ 2 ≤ (1 + |v 0|) ^ 2 * (1 + |v 1|) ^ 2 * (1 + |v 2|) ^ 2 := by
    have h1 : 1 + ‖v‖ ≤ (1 + |v 0|) * (1 + |v 1|) * (1 + |v 2|) := by
      have hextra : 0 ≤ |v 0| * |v 1| + |v 0| * |v 2| + |v 1| * |v 2| + |v 0| * |v 1| * |v 2| := by
        positivity
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    simpa [mul_pow] using h2
  have hexp : Real.exp (-(a * ‖v‖)) ≤
      Real.exp (-((a / 3) * |v 0|)) * Real.exp (-((a / 3) * |v 1|)) * Real.exp (-((a / 3) * |v 2|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [Fin.prod_univ_three]
  calc
    (1 + ‖v‖) ^ 2 * Real.exp (-(a * ‖v‖))
        ≤ ((1 + |v 0|) ^ 2 * (1 + |v 1|) ^ 2 * (1 + |v 2|) ^ 2) *
          (Real.exp (-((a / 3) * |v 0|)) * Real.exp (-((a / 3) * |v 1|)) *
            Real.exp (-((a / 3) * |v 2|))) :=
          mul_le_mul hpoly hexp (Real.exp_nonneg _) (by positivity)
    _ = ((1 + |v 0|) ^ 2 * Real.exp (-((a / 3) * |v 0|))) *
        ((1 + |v 1|) ^ 2 * Real.exp (-((a / 3) * |v 1|))) *
        ((1 + |v 2|) ^ 2 * Real.exp (-((a / 3) * |v 2|))) := by ring

/-- **Absolute convergence and `r ↑ 1` dominated-convergence limit of `L_q U_j` (Prop 4.1 Step 1):**
Directly from `hUj_gap` (Proposition 2.3) and `lem_4_1_geometric_margin`, proves BOTH:
(1) `Integrable (fun y => S.U_j (embed3to4 y) * exp (∑ i, ⟪q i, y i⟫))` (absolute convergence!),
(2) `Tendsto (fun r => laplace4_3D S.U_j (fun i => r • q i)) (𝓝[<] 1) (𝓝 (laplace4_3D S.U_j q))`! -/
theorem prop_4_1_abs_conv_and_limit (S : StrictSignInputs) {z : ℝ} {e : Vec2}
    (hz0 : 0 < z) (hz2 : z < 2 * S.m) (he : ‖e‖ = 1) :
    let q := scatMomenta3D S.m z e
    Integrable
      (fun y : Fin 3 → Vec3 => S.U_j (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (q i.castSucc) (y i)))
      volume ∧
    Tendsto (fun r : ℝ => laplace4_3D S.U_j (fun i => r • q i)) (𝓝[<] (1 : ℝ))
      (𝓝 (laplace4_3D S.U_j q)) := by
  dsimp only
  set q := scatMomenta3D S.m z e
  have hqp := scatMomenta3D_props S.hm hz0 hz2 he
  rcases lem_4_1_geometric_margin S.hm S.hmBar_lo hqp.1 hqp.2.1 hqp.2.2.1 hqp.2.2.2.1 hqp.2.2.2.2 with
    ⟨ε, hε, hmargin⟩
  set ε' : ℝ := min ε (2 * S.m)
  have hε' : 0 < ε' := lt_min hε (by linarith [S.hm])
  -- Uniform pointwise bound for ALL `r ∈ [0, 1]` and ALL `y : Fin 3 → Vec3`:
  have hpoint : ∀ (r : ℝ) (y : Fin 3 → Vec3), 0 ≤ r → r ≤ 1 →
      ‖S.U_j (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))‖ ≤
        S.C_gap * ∏ i : Fin 3, ((1 + ‖y i‖) ^ 2 * Real.exp (-((ε' / 3) * ‖y i‖))) := by
    intro r y hr0 hr1
    set x := embed3to4 y
    have hsum_eq : (∑ i : Fin 3, inner ℝ (q i.castSucc) (y i)) =
        ∑ i : Fin 4, inner ℝ (q i) (x i) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_four]
      simp [x, embed3to4]
    have hsum_r : (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i)) =
        r * ∑ i : Fin 4, inner ℝ (q i) (x i) := by
      rw [← hsum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left]; simp
    -- Step A: `|U_j x * exp(r ∑ q·x)| ≤ C_gap * (1 + diam4 x)^2 * exp(-ε' * diam4 x)`!
    have hdiam_bound :
        |S.U_j x * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))| ≤
          S.C_gap * (1 + diam4 x) ^ 2 * Real.exp (-(ε' * diam4 x)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hsum_r]
      by_cases hpos_s : 0 ≤ ∑ i : Fin 4, inner ℝ (q i) (x i)
      · rcases hmargin x with ⟨u, t, hord, hm_x⟩
        have hgap := S.hUj_gap x u t hord
        have hr_le : r * (∑ i : Fin 4, inner ℝ (q i) (x i)) ≤ ∑ i : Fin 4, inner ℝ (q i) (x i) :=
          mul_le_of_le_one_left hpos_s hr1
        calc
          |S.U_j x| * Real.exp (r * ∑ i : Fin 4, inner ℝ (q i) (x i))
              ≤ (S.C_gap * (1 + diam4 x) ^ 2 *
                  Real.exp (-(S.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * S.m * (t 2 - t 1)))) *
                Real.exp (r * ∑ i : Fin 4, inner ℝ (q i) (x i)) :=
                mul_le_mul_of_nonneg_right hgap (Real.exp_nonneg _)
          _ = S.C_gap * (1 + diam4 x) ^ 2 *
                Real.exp (r * (∑ i : Fin 4, inner ℝ (q i) (x i)) -
                  (S.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * S.m * (t 2 - t 1))) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ S.C_gap * (1 + diam4 x) ^ 2 * Real.exp (-(ε' * diam4 x)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity [S.hC_gap])
                apply Real.exp_le_exp.mpr
                have hε'le : ε' ≤ ε := min_le_left _ _
                nlinarith [diam4_nonneg x]
      · have hneg_s : ∑ i : Fin 4, inner ℝ (q i) (x i) ≤ 0 := le_of_not_ge hpos_s
        have : NeZero (3 : ℕ) := ⟨by decide⟩
        rcases exists_diametral_proj x with ⟨u, t, hord, hsum_t⟩
        have hgap := S.hUj_gap x u t hord
        have hg1 : 0 ≤ t 1 - t 0 := sub_nonneg.mpr hord.2.1
        have hg3 : 0 ≤ t 3 - t 2 := sub_nonneg.mpr hord.2.2.2.1
        have h2m_le : 2 * S.m * diam4 x ≤
            S.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * S.m * (t 2 - t 1) := by
          rw [← hsum_t]; nlinarith [S.hmBar_lo]
        have hr_le0 : r * (∑ i : Fin 4, inner ℝ (q i) (x i)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hr0 hneg_s
        calc
          |S.U_j x| * Real.exp (r * ∑ i : Fin 4, inner ℝ (q i) (x i))
              ≤ (S.C_gap * (1 + diam4 x) ^ 2 *
                  Real.exp (-(S.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * S.m * (t 2 - t 1)))) *
                Real.exp (r * ∑ i : Fin 4, inner ℝ (q i) (x i)) :=
                mul_le_mul_of_nonneg_right hgap (Real.exp_nonneg _)
          _ = S.C_gap * (1 + diam4 x) ^ 2 *
                Real.exp (r * (∑ i : Fin 4, inner ℝ (q i) (x i)) -
                  (S.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * S.m * (t 2 - t 1))) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ S.C_gap * (1 + diam4 x) ^ 2 * Real.exp (-(ε' * diam4 x)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity [S.hC_gap])
                apply Real.exp_le_exp.mpr
                have hε'le : ε' ≤ 2 * S.m := min_le_right _ _
                nlinarith [diam4_nonneg x]
    -- Step B: Compare `diam4 (embed3to4 y)` with `‖y 0‖, ‖y 1‖, ‖y 2‖`:
    -- Since `x 3 = 0`, `‖y i‖ = ‖x i - x 3‖ ≤ diam4 x`, and `diam4 x ≤ 2 * (‖y 0‖ + ‖y 1‖ + ‖y 2‖)`!
    have hnorm_le_d : ∀ i : Fin 3, ‖y i‖ ≤ diam4 x := by
      intro i
      have h := norm_sub_le_diam4 x i.castSucc 3
      fin_cases i <;> simpa [x, embed3to4] using h
    have hd_ge : (‖y 0‖ + ‖y 1‖ + ‖y 2‖) / 3 ≤ diam4 x := by
      linarith [hnorm_le_d 0, hnorm_le_d 1, hnorm_le_d 2]
    have hd_le : diam4 x ≤ 2 * (‖y 0‖ + ‖y 1‖ + ‖y 2‖) := by
      have htri : ∀ a b : Vec3, ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le
      unfold diam4
      simp only [x, embed3to4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero]
      apply max_le
      · apply max_le
        · apply max_le <;> linarith [htri (y 0) (y 1), htri (y 0) (y 2), norm_nonneg (y 0),
            norm_nonneg (y 1), norm_nonneg (y 2)]
        · apply max_le <;> linarith [htri (y 1) (y 2), norm_nonneg (y 0),
            norm_nonneg (y 1), norm_nonneg (y 2)]
      · apply max_le <;> linarith [norm_nonneg (y 0), norm_nonneg (y 1), norm_nonneg (y 2)]
    -- Wait: `(1 + diam4 x)^2 ≤ (1 + 2*(‖y 0‖+‖y 1‖+‖y 2‖))^2 ≤ 4 * (1 + ‖y 0‖)^2 * (1 + ‖y 1‖)^2 * (1 + ‖y 2‖)^2`!
    -- Even better: notice `diam4 x ≤ ‖y 0‖ + ‖y 1‖ + ‖y 2‖ + max(‖y 0‖, ‖y 1‖, ‖y 2‖)`, wait `2 * (‖y 0‖ + ‖y 1‖ + ‖y 2‖)` gives factor `4`,
    -- actually we want NO factor `4`? Wait: `4` can be absorbed into `4 * S.C_gap`, OR check if `diam4 x ≤ ‖y 0‖ + ‖y 1‖ + ‖y 2‖`?
    -- `‖y 0 - y 1‖ ≤ ‖y 0‖ + ‖y 1‖ ≤ ‖y 0‖ + ‖y 1‖ + ‖y 2‖`!! YES! NO FACTOR OF 2 AT ALL!!
    have hd_le1 : diam4 x ≤ ‖y 0‖ + ‖y 1‖ + ‖y 2‖ := by
      have htri : ∀ a b : Vec3, ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le
      unfold diam4
      simp only [x, embed3to4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero]
      apply max_le
      · apply max_le
        · apply max_le <;> linarith [htri (y 0) (y 1), htri (y 0) (y 2), norm_nonneg (y 0),
            norm_nonneg (y 1), norm_nonneg (y 2)]
        · apply max_le <;> linarith [htri (y 1) (y 2), norm_nonneg (y 0),
            norm_nonneg (y 1), norm_nonneg (y 2)]
      · apply max_le <;> linarith [norm_nonneg (y 0), norm_nonneg (y 1), norm_nonneg (y 2)]
    have hpoly : (1 + diam4 x) ^ 2 ≤ (1 + ‖y 0‖) ^ 2 * (1 + ‖y 1‖) ^ 2 * (1 + ‖y 2‖) ^ 2 := by
      have h1 : 1 + diam4 x ≤ (1 + ‖y 0‖) * (1 + ‖y 1‖) * (1 + ‖y 2‖) := by
        have hextra : 0 ≤ ‖y 0‖ * ‖y 1‖ + ‖y 0‖ * ‖y 2‖ + ‖y 1‖ * ‖y 2‖ + ‖y 0‖ * ‖y 1‖ * ‖y 2‖ := by
          positivity
        linarith
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity [diam4_nonneg x]) h1 2
    have hexp : Real.exp (-(ε' * diam4 x)) ≤
        Real.exp (-((ε' / 3) * ‖y 0‖)) * Real.exp (-((ε' / 3) * ‖y 1‖)) *
          Real.exp (-((ε' / 3) * ‖y 2‖)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [Real.norm_eq_abs, Fin.prod_univ_three]
    refine le_trans hdiam_bound ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ S.hC_gap
    calc
      (1 + diam4 x) ^ 2 * Real.exp (-(ε' * diam4 x))
          ≤ ((1 + ‖y 0‖) ^ 2 * (1 + ‖y 1‖) ^ 2 * (1 + ‖y 2‖) ^ 2) *
            (Real.exp (-((ε' / 3) * ‖y 0‖)) * Real.exp (-((ε' / 3) * ‖y 1‖)) *
              Real.exp (-((ε' / 3) * ‖y 2‖))) :=
            mul_le_mul hpoly hexp (Real.exp_nonneg _) (by positivity)
      _ = ((1 + ‖y 0‖) ^ 2 * Real.exp (-((ε' / 3) * ‖y 0‖))) *
          ((1 + ‖y 1‖) ^ 2 * Real.exp (-((ε' / 3) * ‖y 1‖))) *
          ((1 + ‖y 2‖) ^ 2 * Real.exp (-((ε' / 3) * ‖y 2‖))) := by ring
  let bound : (Fin 3 → Vec3) → ℝ :=
    fun y => S.C_gap * ∏ i : Fin 3, ((1 + ‖y i‖) ^ 2 * Real.exp (-((ε' / 3) * ‖y i‖)))
  have hbound_int : Integrable bound volume :=
    (integrable_prod_fin3 (integrable_poly_exp_vec3 (a := ε' / 3) (by positivity))).const_mul S.C_gap
  have hmeas_r : ∀ r : ℝ,
      AEStronglyMeasurable
        (fun y : Fin 3 → Vec3 => S.U_j (embed3to4 y) * Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i)))
        volume := by
    intro r
    have hc : Continuous (fun y : Fin 3 → Vec3 => Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))) := by
      fun_prop
    exact S.hUj_meas.mul hc.aestronglyMeasurable
  constructor
  · refine hbound_int.mono' (by simpa using hmeas_r 1) (Eventually.of_forall fun y => ?_)
    simpa using hpoint 1 y zero_le_one le_rfl
  · -- Apply dominated convergence along `𝓝[<] 1`!
    unfold laplace4_3D
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hmeas_r) ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact Eventually.of_forall fun y => hpoint r y hr0.le hr1.le
    · refine Eventually.of_forall fun y => ?_
      have hc : Continuous (fun r : ℝ => S.U_j (embed3to4 y) *
          Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))) := by
        have hrew : (fun r : ℝ => S.U_j (embed3to4 y) *
            Real.exp (∑ i : Fin 3, inner ℝ (r • q i.castSucc) (y i))) =
          (fun r : ℝ => S.U_j (embed3to4 y) *
            Real.exp (r * ∑ i : Fin 3, inner ℝ (q i.castSucc) (y i))) := by
          ext r; congr 2; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left]; simp
        rw [hrew]; fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds

/-- Proposition 4.1 (`scat12:strict`):
For every `0 < z < 2m` and unit `e ∈ ℝ²`:
(1) `laplace4_3D S.U_j (scatMomenta3D S.m z e)` converges absolutely (`Integrable`),
(2) `laplace4_3D S.U_j (scatMomenta3D S.m z e) ≤ -2 Z⁴ / (B(z, e) + c_lam) < 0`. -/
theorem prop_4_1_strict_sign (S : StrictSignInputs) {z : ℝ} {e : Vec2}
    (hz0 : 0 < z) (hz2 : z < 2 * S.m) (he : ‖e‖ = 1) :
    Integrable
      (fun y : Fin 3 → Vec3 =>
        S.U_j (embed3to4 y) *
          Real.exp (∑ i : Fin 3, inner ℝ (scatMomenta3D S.m z e i.castSucc) (y i)))
      volume ∧
    laplace4_3D S.U_j (scatMomenta3D S.m z e) ≤ -(2 * S.Z ^ 4) / (S.B z e + S.c_lam) ∧
    -(2 * S.Z ^ 4) / (S.B z e + S.c_lam) < 0 := by
  rcases prop_4_1_abs_conv_and_limit S hz0 hz2 he with ⟨hint, hlim_lhs⟩
  have hBpos : 0 < S.B z e + S.c_lam := add_pos_of_pos_of_nonneg (S.hB_pos z e hz0 hz2 he) S.hc_lam
  have hneg : -(2 * S.Z ^ 4) / (S.B z e + S.c_lam) < 0 := by
    apply div_neg_of_neg_of_pos _ hBpos
    have : 0 < S.Z ^ 4 := pow_pos S.hZ 4
    linarith
  refine ⟨hint, ?_, hneg⟩
  have hlim_rhs :
      Tendsto (fun r : ℝ => -(2 * (S.poleFactor r) ^ 4 * (S.smearFactor r) ^ 4) / (S.B_reg r z e + S.c_lam))
        (𝓝[<] (1 : ℝ)) (𝓝 (-(2 * S.Z ^ 4) / (S.B z e + S.c_lam))) := by
    have hnum : Tendsto (fun r : ℝ => -(2 * (S.poleFactor r) ^ 4 * (S.smearFactor r) ^ 4))
        (𝓝[<] (1 : ℝ)) (𝓝 (-(2 * S.Z ^ 4))) := by
      have h1 := ((S.hpole_lim.pow 4).const_mul 2).mul (S.hsmear_lim.pow 4)
      simpa using h1.neg
    have hden : Tendsto (fun r : ℝ => S.B_reg r z e + S.c_lam)
        (𝓝[<] (1 : ℝ)) (𝓝 (S.B z e + S.c_lam)) :=
      (S.hB_lim z e hz0 hz2 he).add tendsto_const_nhds
    exact hnum.div hden hBpos.ne'
  apply le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [hmem] with r ⟨hr0, hr1⟩
  have hibp := S.hibp z e r hz0 hz2 he hr0 hr1
  rcases S.hPartK_strict z e r hz0 hz2 he hr0 hr1 with ⟨hBr_pos, hD_le⟩
  have hfactor_pos : 0 < (S.m ^ 2 - r ^ 2 * S.m ^ 2) ^ 4 := by
    apply pow_pos
    have : r ^ 2 < 1 := by nlinarith
    nlinarith [sq_pos_of_pos S.hm]
  have hsmear_nn : 0 ≤ (S.smearFactor r) ^ 4 := by
    have h2 : (S.smearFactor r) ^ 4 = ((S.smearFactor r) ^ 2) ^ 2 := by ring
    rw [h2]; exact sq_nonneg _
  have hmul :
      (S.poleFactor r) ^ 4 / (S.B_reg r z e + S.c_lam) * (S.smearFactor r) ^ 4 ≤
        S.LqD_reg r z e * (S.smearFactor r) ^ 4 * (S.m ^ 2 - r ^ 2 * S.m ^ 2) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_right hD_le (mul_nonneg hsmear_nn hfactor_pos.le)
    have hsimp :
        (S.poleFactor r) ^ 4 / ((S.m ^ 2 - r ^ 2 * S.m ^ 2) ^ 4 * (S.B_reg r z e + S.c_lam)) *
          ((S.smearFactor r) ^ 4 * (S.m ^ 2 - r ^ 2 * S.m ^ 2) ^ 4) =
        (S.poleFactor r) ^ 4 / (S.B_reg r z e + S.c_lam) * (S.smearFactor r) ^ 4 := by
      have h1mr : 1 - r ^ 2 ≠ 0 := by nlinarith
      field_simp [hfactor_pos.ne', hBr_pos.ne', S.hm.ne', h1mr]
    rw [hsimp] at h1
    linarith [h1]
  rw [← hibp] at hmul
  have h2 : 2 * ((S.poleFactor r) ^ 4 / (S.B_reg r z e + S.c_lam) * (S.smearFactor r) ^ 4) =
      (2 * (S.poleFactor r) ^ 4 * (S.smearFactor r) ^ 4) / (S.B_reg r z e + S.c_lam) := by ring
  rw [neg_div]
  linarith

/-- Theorem 1.1 (`thm:scatter`, 3D `φ⁴` Scattering):
For every open nonempty interval `I ⊆ (2m, 2m + ε₀)`, every `rP > 0`, and every two open
subsets `U, V ⊆ ℝ²` meeting the unit circle `S¹`, there exist two-particle wave packets
`f, g` in `I × B(0, rP) × U` and `I × B(0, rP) × V` with `⟨Ω_+ g, Ω_- f⟩ ≠ ⟨g, f⟩`.
Moreover, if `U` and `V` are disjoint modulo antipodal identification, then `⟨g, f⟩ = 0`
and hence `⟨Ω_+ g, Ω_- f⟩ ≠ 0` (the particles change direction with positive probability). -/
theorem thm_1_1_scattering_3d {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Scattering3DInputs H) :
    ∀ (I : Set ℝ) (rP : ℝ) (U V : Set Vec2),
      IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * S.strict.m) (2 * S.strict.m + S.ε₀) →
      0 < rP →
      IsOpen U → (U ∩ UnitCircle2).Nonempty →
      IsOpen V → (V ∩ UnitCircle2).Nonempty →
      ∃ f g : S.Packet,
        S.inRegion I rP U f ∧ S.inRegion I rP V g ∧
        S.scatInner g f ≠ S.freeInner g f ∧
        (DisjointModAntipodal U V → S.freeInner g f = 0 ∧ S.scatInner g f ≠ 0) := by
  intro I rP U V hIo hIne hIsub hrP hUo hUne hVo hVne
  by_contra hnone
  push Not at hnone
  have hall : ∀ f g : S.Packet, S.inRegion I rP U f → S.inRegion I rP V g →
      S.scatInner g f = S.freeInner g f := by
    intro f g hf hg
    by_contra hne
    rcases hnone f g hf hg hne with ⟨hdisj, hcontra⟩
    have horth := S.hdisjoint_orth I rP U V f g hf hg hdisj
    have hne0 : S.scatInner g f ≠ 0 := by rwa [horth] at hne
    exact hne0 (hcontra horth)
  rcases S.hGoel223_vanish I rP U V hIo hIne hIsub hrP hUo hUne hVo hVne hall with
    ⟨z, e, hz0, hz2, he, hzero⟩
  have hstrict := prop_4_1_strict_sign S.strict hz0 hz2 he
  linarith [hstrict.2.1, hstrict.2.2]

end HardDiskScattering.Proofs
