-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardDiskScattering.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace HardDiskScattering.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 2: The Decay in Time (Lemmas 2.1, 2.2, Proposition 2.3) -/

/-- Algebraic core of Lemma 2.1: the multiplier `(m² - s²) Q(-s²)` vanishes at `s = m`
and at every `s ∈ D`. -/
lemma multiplier_eq_zero_of_mem {D : Finset ℝ} {m s : ℝ} (hs : s = m ∨ s ∈ D) :
    (m ^ 2 - s ^ 2) * QPoly D m (-(s ^ 2)) = 0 := by
  rcases hs with rfl | hsD
  · simp
  · unfold QPoly
    rw [Finset.prod_eq_zero hsD]
    · simp
    · simp

/-- Lemma 2.1 (`mass12:above`), part 1: the vector `j(e₀)Ω` has spectral support in `[mBar, ∞)`,
so `0 ≤ Re ⟪j, e^{-tH} j⟫ ≤ e^{-mBar * t} ‖j‖²`. -/
theorem lem_2_1_above_semigroup {d_sp : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (I : DecayInputs d_sp H)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (inner ℂ I.jVec (I.semigroup t I.jVec)).re ∧
    (inner ℂ I.jVec (I.semigroup t I.jVec)).re ≤
      Real.exp (-(I.mBar * t)) * ‖I.jVec‖ ^ 2 := by
  have hspec_t := I.hjVec_spec t ht
  have hspec_0 := I.hjVec_spec 0 le_rfl
  rw [I.hsemi_zero, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at hspec_0
  have hnorm_sq :
      ‖I.jVec‖ ^ 2 =
        ∫ sp : ℝ × EuclideanSpace ℝ (Fin d_sp),
          ((I.m ^ 2 - sp.1 ^ 2) * QPoly I.oddMasses I.m (-(sp.1 ^ 2))) ^ 2 ∂I.specMeasure := by
    have h0' : ((‖I.jVec‖ : ℂ) ^ 2).re = ‖I.jVec‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [h0'] using hspec_0
  have hae_supp : ∀ᵐ sp : ℝ × EuclideanSpace ℝ (Fin d_sp) ∂I.specMeasure, I.m ≤ sp.1 := by
    rw [ae_iff]
    exact I.hspec_support
  have hae_gap : ∀ᵐ sp : ℝ × EuclideanSpace ℝ (Fin d_sp) ∂I.specMeasure,
      ¬ (sp.1 ∈ Set.Ioc I.m I.mBar ∧ sp.1 ∉ I.oddMasses) := by
    rw [ae_iff]
    convert I.hspec_gap using 1
    congr 1
    ext sp
    simp [Set.mem_Ioc, and_assoc]
  have hnonneg :
      0 ≤ ∫ sp : ℝ × EuclideanSpace ℝ (Fin d_sp),
        ((I.m ^ 2 - sp.1 ^ 2) * QPoly I.oddMasses I.m (-(sp.1 ^ 2))) ^ 2 *
          Real.exp (-(t * dispEnergy sp.1 sp.2)) ∂I.specMeasure := by
    apply integral_nonneg
    intro sp
    exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  constructor
  · rw [hspec_t]; exact hnonneg
  · rw [hspec_t, hnorm_sq, ← integral_const_mul]
    have hint_rhs :
        Integrable (fun sp : ℝ × EuclideanSpace ℝ (Fin d_sp) =>
          Real.exp (-(I.mBar * t)) *
            ((I.m ^ 2 - sp.1 ^ 2) * QPoly I.oddMasses I.m (-(sp.1 ^ 2))) ^ 2) I.specMeasure := by
      have h0int := I.hjVec_spec_int 0 le_rfl
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h0int
      exact h0int.const_mul _
    apply integral_mono_ae (I.hjVec_spec_int t ht) hint_rhs
    filter_upwards [hae_supp, hae_gap] with sp hs_ge hs_gap
    by_cases hsm : sp.1 = I.m
    · rw [multiplier_eq_zero_of_mem (Or.inl hsm)]; simp
    · by_cases hsD : sp.1 ∈ I.oddMasses
      · rw [multiplier_eq_zero_of_mem (Or.inr hsD)]; simp
      · have hs_gt : I.m < sp.1 := lt_of_le_of_ne hs_ge (Ne.symm hsm)
        have hs_bar : I.mBar < sp.1 := by
          by_contra hle
          exact hs_gap ⟨⟨hs_gt, le_of_not_gt hle⟩, hsD⟩
        -- Prove `H ≥ M`, i.e. `dispEnergy sp.1 sp.2 = √(sp.1² + ‖sp.2‖²) ≥ sp.1 > mBar`!
        have hH_ge_M : sp.1 ≤ dispEnergy sp.1 sp.2 := by
          unfold dispEnergy
          exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖sp.2‖])
        have hexp : Real.exp (-(t * dispEnergy sp.1 sp.2)) ≤ Real.exp (-(I.mBar * t)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        calc
          ((I.m ^ 2 - sp.1 ^ 2) * QPoly I.oddMasses I.m (-(sp.1 ^ 2))) ^ 2 *
              Real.exp (-(t * dispEnergy sp.1 sp.2))
              ≤ ((I.m ^ 2 - sp.1 ^ 2) * QPoly I.oddMasses I.m (-(sp.1 ^ 2))) ^ 2 *
                  Real.exp (-(I.mBar * t)) :=
                mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
          _ = Real.exp (-(I.mBar * t)) *
                ((I.m ^ 2 - sp.1 ^ 2) * QPoly I.oddMasses I.m (-(sp.1 ^ 2))) ^ 2 := by ring

/-- Lemma 2.1 (`mass12:above`), part 2: `‖e^{-tH} j(e₀)Ω‖ ≤ e^{-mBar * t} ‖j(e₀)Ω‖` for `t ≥ 0`. -/
theorem lem_2_1_above_norm {d_sp : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (I : DecayInputs d_sp H)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖I.semigroup t I.jVec‖ ≤ Real.exp (-(I.mBar * t)) * ‖I.jVec‖ := by
  have h2t : 0 ≤ 2 * t := by linarith
  have hsq : ‖I.semigroup t I.jVec‖ ^ 2 = (inner ℂ I.jVec (I.semigroup (2 * t) I.jVec)).re := by
    have hadd : I.semigroup (2 * t) = (I.semigroup t).comp (I.semigroup t) := by
      rw [two_mul]
      exact I.hsemi_add t t ht ht
    rw [hadd, ContinuousLinearMap.comp_apply, I.hsemi_symm t ht, inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hle := (lem_2_1_above_semigroup I h2t).2
  rw [← hsq] at hle
  have hle' : ‖I.semigroup t I.jVec‖ ^ 2 ≤ (Real.exp (-(I.mBar * t)) * ‖I.jVec‖) ^ 2 := by
    calc
      ‖I.semigroup t I.jVec‖ ^ 2 ≤ Real.exp (-(I.mBar * (2 * t))) * ‖I.jVec‖ ^ 2 := hle
      _ = (Real.exp (-(I.mBar * t)) * ‖I.jVec‖) ^ 2 := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 2; push_cast; ring
  nlinarith [norm_nonneg (I.semigroup t I.jVec),
             mul_nonneg (Real.exp_nonneg (-(I.mBar * t))) (norm_nonneg I.jVec)]

/-- Lemma 2.1 (`mass12:above`), part 3: for all `x, y`, `|E[j(x) j(y)]| ≤ C e^{-mBar ‖x - y‖}`. -/
theorem lem_2_1_above {d_sp : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (I : DecayInputs d_sp H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : EuclideanSpace ℝ (Fin (d_sp + 1)),
        |I.covJ x y| ≤ C * Real.exp (-(I.mBar * ‖x - y‖)) := by
  refine ⟨max I.C_cov0 (‖I.jVec‖ ^ 2) * Real.exp (2 * I.mBar),
          mul_nonneg (le_trans I.hC_cov0 (le_max_left _ _)) (Real.exp_nonneg _), ?_⟩
  intro x y
  by_cases h2 : 2 ≤ ‖x - y‖
  · rw [I.hcovJ_refl x y h2]
    have ht : 0 ≤ ‖x - y‖ - 2 := sub_nonneg.mpr h2
    have hsemi := lem_2_1_above_semigroup I ht
    rw [abs_of_nonneg hsemi.1]
    calc
      (inner ℂ I.jVec (I.semigroup (‖x - y‖ - 2) I.jVec)).re
          ≤ Real.exp (-(I.mBar * (‖x - y‖ - 2))) * ‖I.jVec‖ ^ 2 := hsemi.2
      _ = ‖I.jVec‖ ^ 2 * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * ‖x - y‖)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ max I.C_cov0 (‖I.jVec‖ ^ 2) * Real.exp (2 * I.mBar) *
            Real.exp (-(I.mBar * ‖x - y‖)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  · have hlt : ‖x - y‖ < 2 := lt_of_not_ge h2
    have hshort := I.hcovJ_short x y hlt
    have hmBar_pos : 0 < I.mBar := by linarith [I.hm, I.hmBar_lo]
    have hexp1 : 1 ≤ Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * ‖x - y‖)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc
      |I.covJ x y| ≤ I.C_cov0 := hshort
      _ ≤ max I.C_cov0 (‖I.jVec‖ ^ 2) := le_max_left _ _
      _ = max I.C_cov0 (‖I.jVec‖ ^ 2) * 1 := (mul_one _).symm
      _ ≤ max I.C_cov0 (‖I.jVec‖ ^ 2) *
            (Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * ‖x - y‖))) :=
        mul_le_mul_of_nonneg_left hexp1 (le_trans I.hC_cov0 (le_max_left _ _))
      _ = max I.C_cov0 (‖I.jVec‖ ^ 2) * Real.exp (2 * I.mBar) *
            Real.exp (-(I.mBar * ‖x - y‖)) := by ring

/-- Lemma 2.2 (`mass12:slabs`): induction on `n` for the sharp-time Markov slab transfer-operator
expectation `E[A f₁ ⋯ fₙ A'] = ⟪u, e^{-g₀ H} B₁ e^{-g₁ H} ⋯ Bₙ e^{-gₙ H} v⟫`. -/
theorem lem_2_2_slabs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : MarkovSlabData H) :
    ∀ (n : ℕ) (gaps : Fin (n + 1) → ℝ) (B : Fin n → (H →L[ℂ] H)) (u v : H),
      M.slabExpect n gaps B u v = inner ℂ u (slabChainOp M.semigroup n gaps B v) := by
  intro n
  induction n with
  | zero =>
    intro gaps B u v
    have hgaps : gaps = fun _ => gaps 0 := by
      ext i; fin_cases i; rfl
    have hB : B = Fin.elim0 := by
      ext i; exact Fin.elim0 i
    rw [hgaps, hB, M.hstep_zero]
    rfl
  | succ n ih =>
    intro gaps B u v
    rw [M.hstep_succ, ih]
    rfl

/-- `diam4 x ≥ 0`. -/
lemma diam4_nonneg {d : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin d)) : 0 ≤ diam4 x := by
  unfold diam4
  exact le_trans (norm_nonneg (x 0 - x 1))
    (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))

/-- Every pairwise distance `‖x i - x j‖` is at most `diam4 x`. -/
lemma norm_sub_le_diam4 {d : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin d)) (i j : Fin 4) :
    ‖x i - x j‖ ≤ diam4 x := by
  have h01 : ‖x 0 - x 1‖ ≤ diam4 x := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have h02 : ‖x 0 - x 2‖ ≤ diam4 x := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have h03 : ‖x 0 - x 3‖ ≤ diam4 x := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have h12 : ‖x 1 - x 2‖ ≤ diam4 x := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have h13 : ‖x 1 - x 3‖ ≤ diam4 x := le_max_of_le_right (le_max_left _ _)
  have h23 : ‖x 2 - x 3‖ ≤ diam4 x := le_max_of_le_right (le_max_right _ _)
  have hnn : 0 ≤ diam4 x := diam4_nonneg x
  fin_cases i <;> fin_cases j <;> simp only [sub_self, norm_zero]
  all_goals first
    | exact hnn | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | (rwa [norm_sub_rev])

/-- Elementary diameter-vs-projection inequality for four points. -/
lemma proj_diff_le_diam4 {d : ℕ} (x : Fin 4 → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (i j : Fin 4) :
    |inner ℝ u (x i) - inner ℝ u (x j)| ≤ diam4 x := by
  have h1 : |inner ℝ u (x i) - inner ℝ u (x j)| ≤ ‖x i - x j‖ := by
    rw [← inner_sub_right]
    calc
      |inner ℝ u (x i - x j)| ≤ ‖u‖ * ‖x i - x j‖ := abs_real_inner_le_norm _ _
      _ = ‖x i - x j‖ := by rw [hu, one_mul]
  exact le_trans h1 (norm_sub_le_diam4 x i j)

/-- Symmetry of the sum of the three pairings of 4 elements under any permutation `σ : Equiv.Perm (Fin 4)`. -/
lemma three_pairings_perm_eq {α : Type*} (c : α → α → ℝ)
    (hcs : ∀ a b, c a b = c b a) (x : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) :
    c (x 0) (x 1) * c (x 2) (x 3) + c (x 0) (x 2) * c (x 1) (x 3) +
      c (x 0) (x 3) * c (x 1) (x 2) =
    c (x (σ 0)) (x (σ 1)) * c (x (σ 2)) (x (σ 3)) +
      c (x (σ 0)) (x (σ 2)) * c (x (σ 1)) (x (σ 3)) +
      c (x (σ 0)) (x (σ 3)) * c (x (σ 1)) (x (σ 2)) := by
  have hswap : ∀ (y : Fin 4 → α) (i j : Fin 4),
      c (y 0) (y 1) * c (y 2) (y 3) + c (y 0) (y 2) * c (y 1) (y 3) +
        c (y 0) (y 3) * c (y 1) (y 2) =
      c (y (Equiv.swap i j 0)) (y (Equiv.swap i j 1)) * c (y (Equiv.swap i j 2)) (y (Equiv.swap i j 3)) +
        c (y (Equiv.swap i j 0)) (y (Equiv.swap i j 2)) * c (y (Equiv.swap i j 1)) (y (Equiv.swap i j 3)) +
        c (y (Equiv.swap i j 0)) (y (Equiv.swap i j 3)) * c (y (Equiv.swap i j 1)) (y (Equiv.swap i j 2)) := by
    intro y i j
    fin_cases i <;> fin_cases j <;>
      simp [Equiv.swap_apply_def,
        hcs (y 1) (y 0), hcs (y 2) (y 0), hcs (y 3) (y 0),
        hcs (y 2) (y 1), hcs (y 3) (y 1), hcs (y 3) (y 2)] <;> ring
  revert x
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · intro x; rfl
  · intro τ i j _ ih x
    rw [hswap x i j]
    simpa [Equiv.Perm.mul_apply] using ih (x ∘ Equiv.swap i j)

/-- For any four points `x`, there exists a unit vector `u` and sorted projection `t`
with `g₁ + g₂ + g₃ = diam4 x` (take a line through two diametral points). -/
lemma exists_diametral_proj {d : ℕ} [NeZero d] (x : Fin 4 → EuclideanSpace ℝ (Fin d)) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (t : Fin 4 → ℝ),
      IsProjOrder x u t ∧ (t 1 - t 0) + (t 2 - t 1) + (t 3 - t 2) = diam4 x := by
  by_cases hd0 : diam4 x = 0
  · let e0 : EuclideanSpace ℝ (Fin d) :=
      EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hsame : ∀ i : Fin 4, x i = x 0 := by
      intro i
      have hle : ‖x i - x 0‖ ≤ diam4 x := norm_sub_le_diam4 x i 0
      rw [hd0] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    refine ⟨e0, fun _ => inner ℝ e0 (x 0), ⟨he0, le_rfl, le_rfl, le_rfl, Equiv.refl _, ?_⟩, ?_⟩
    · intro i; simp [hsame i]
    · simp [hd0]
  · have hdpos : 0 < diam4 x := lt_of_le_of_ne (diam4_nonneg x) (Ne.symm hd0)
    have hexpair : ∃ i0 j0 : Fin 4, ‖x i0 - x j0‖ = diam4 x := by
      unfold diam4
      rcases max_choice
        (max (max ‖x 0 - x 1‖ ‖x 0 - x 2‖) (max ‖x 0 - x 3‖ ‖x 1 - x 2‖))
        (max ‖x 1 - x 3‖ ‖x 2 - x 3‖) with h1 | h1
      · rw [h1]
        rcases max_choice (max ‖x 0 - x 1‖ ‖x 0 - x 2‖) (max ‖x 0 - x 3‖ ‖x 1 - x 2‖) with h2 | h2
        · rw [h2]
          rcases max_choice ‖x 0 - x 1‖ ‖x 0 - x 2‖ with h3 | h3
          · exact ⟨0, 1, h3.symm⟩
          · exact ⟨0, 2, h3.symm⟩
        · rw [h2]
          rcases max_choice ‖x 0 - x 3‖ ‖x 1 - x 2‖ with h3 | h3
          · exact ⟨0, 3, h3.symm⟩
          · exact ⟨1, 2, h3.symm⟩
      · rw [h1]
        rcases max_choice ‖x 1 - x 3‖ ‖x 2 - x 3‖ with h2 | h2
        · exact ⟨1, 3, h2.symm⟩
        · exact ⟨2, 3, h2.symm⟩
    rcases hexpair with ⟨i0, j0, hij⟩
    let u : EuclideanSpace ℝ (Fin d) := (diam4 x)⁻¹ • (x i0 - x j0)
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdpos, hij, inv_mul_cancel₀ hd0]
    let f : Fin 4 → ℝ := fun k => inner ℝ u (x k)
    let σ : Equiv.Perm (Fin 4) := Tuple.sort f
    let t : Fin 4 → ℝ := f ∘ σ
    have hmono : Monotone t := Tuple.monotone_sort f
    have ht01 : t 0 ≤ t 1 := hmono (by decide : (0 : Fin 4) ≤ 1)
    have ht12 : t 1 ≤ t 2 := hmono (by decide : (1 : Fin 4) ≤ 2)
    have ht23 : t 2 ≤ t 3 := hmono (by decide : (2 : Fin 4) ≤ 3)
    have hdiff_le : t 3 - t 0 ≤ diam4 x := by
      have h := proj_diff_le_diam4 x u hu (σ 3) (σ 0)
      exact le_trans (le_abs_self _) h
    have hdiff_ge : diam4 x ≤ t 3 - t 0 := by
      have hhi : f i0 ≤ t 3 := by
        have : f i0 = t (σ.symm i0) := by simp [t]
        rw [this]
        exact hmono (Fin.le_last _)
      have hlo : t 0 ≤ f j0 := by
        have : f j0 = t (σ.symm j0) := by simp [t]
        rw [this]
        exact hmono (Fin.zero_le _)
      have hval : f i0 - f j0 = diam4 x := by
        dsimp [f, u]
        rw [← inner_sub_right, inner_smul_left, real_inner_self_eq_norm_sq, hij]
        simp [sq, hd0]
      linarith
    refine ⟨u, t, ⟨hu, ht01, ht12, ht23, σ, fun i => rfl⟩, ?_⟩
    linarith

/-- Exponential clipping inequality: for any `m > 0`, `pExp > 1`, `C_mom > 0`, choosing
`t = 12 m + 1` makes the clipping error `≤ K exp(-3 m D)` for all `D ≥ 1`. -/
lemma clipping_beats_linear {m pExp C_mom : ℝ} (hm : 0 < m) (_hp : 1 < pExp) (hC : 0 < C_mom) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ D : ℝ, 1 ≤ D →
        ∃ t : ℝ, 0 < t ∧
          C_mom * Real.exp ((C_mom * (1 + t ^ pExp) - t * D) / 4) ≤
            K * Real.exp (-(3 * m * D)) := by
  let t0 : ℝ := 12 * m + 1
  have ht0 : 0 < t0 := by linarith
  refine ⟨C_mom * Real.exp (C_mom * (1 + t0 ^ pExp) / 4),
          mul_nonneg hC.le (Real.exp_nonneg _), ?_⟩
  intro D hD
  refine ⟨t0, ht0, ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  dsimp [t0]
  nlinarith

/-- Helper to lift a `C * E_tgt` bound to `C * D^2 * E_tgt` when `1 ≤ D^2`. -/
lemma mul_le_mul_D2 {a D2 e : ℝ} (ha : 0 ≤ a) (hD2 : 1 ≤ D2) (he : 0 ≤ e) :
    a * e ≤ a * D2 * e := by
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hD2) he

set_option maxHeartbeats 400000 in
/-- Proposition 2.3 (`mass12:gap`, Product gap):
For every four points `x` and every unit direction `u` with sorted projections `t 0 ≤ t 1 ≤ t 2 ≤ t 3`
and gaps `g₁ = t 1 - t 0`, `g₂ = t 2 - t 1`, `g₃ = t 3 - t 2`,
`|U_j(x)| ≤ C (1 + diam4 x)² exp(-mBar (g₁ + g₃) - 2 m g₂)`.
In particular, `|U_j(x)| ≤ C (1 + diam4 x)² exp(-2 m diam4 x)`. -/
theorem prop_2_3_product_gap {d_sp : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (I : DecayInputs d_sp H) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)))
         (u : EuclideanSpace ℝ (Fin (d_sp + 1))) (t : Fin 4 → ℝ),
        IsProjOrder x u t →
        |I.U_j x| ≤
          C * (1 + diam4 x) ^ 2 *
            Real.exp (-(I.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * I.m * (t 2 - t 1)))) ∧
      (∀ x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)),
        |I.U_j x| ≤ C * (1 + diam4 x) ^ 2 * Real.exp (-(2 * I.m * diam4 x))) := by
  rcases lem_2_1_above I with ⟨C2, hC2, hcov⟩
  rcases clipping_beats_linear I.hm I.hpExp I.hC_mom with ⟨Kclip, hKclip, hclip⟩
  have hmBar_pos : 0 < I.mBar := by linarith [I.hm, I.hmBar_lo]
  let M_vec : ℝ := max I.C_mom ‖I.jVec‖
  have hM_vec : 0 ≤ M_vec := le_trans I.hC_mom.le (le_max_left _ _)
  let E_pad : ℝ := Real.exp (4 * I.mBar + 4 * I.m)
  have hE_pad : 1 ≤ E_pad := Real.one_le_exp (by linarith [I.hm, hmBar_pos])
  have hE_pad0 : 0 ≤ E_pad := le_trans zero_le_one hE_pad
  let C_main : ℝ :=
    3 * C2 ^ 2 * Real.exp (4 * I.m) +
    2 * Kclip +
    I.C_mom * E_pad +
    2 * M_vec ^ 2 * E_pad
  have hC_main : 0 ≤ C_main := by
    dsimp [C_main]
    have h1 : 0 ≤ 3 * C2 ^ 2 * Real.exp (4 * I.m) := by positivity
    have h2 : 0 ≤ I.C_mom * E_pad := mul_nonneg I.hC_mom.le hE_pad0
    have h3 : 0 ≤ 2 * M_vec ^ 2 * E_pad := mul_nonneg (by positivity) hE_pad0
    linarith
  have houter : ∀ (g : ℝ) (v : H), 0 ≤ g → ‖v‖ ≤ I.C_mom →
      (2 < g → ∀ s : ℝ, 0 ≤ s → ‖I.semigroup s v‖ ≤ ‖I.semigroup s I.jVec‖) →
      ‖I.semigroup (max 0 (g - 2)) v‖ ≤ M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g)) := by
    intro g v hg hv hcut
    by_cases hgt : 2 < g
    · have hs : 0 ≤ g - 2 := by linarith
      rw [max_eq_right hs]
      calc
        ‖I.semigroup (g - 2) v‖ ≤ ‖I.semigroup (g - 2) I.jVec‖ := hcut hgt (g - 2) hs
        _ ≤ Real.exp (-(I.mBar * (g - 2))) * ‖I.jVec‖ := lem_2_1_above_norm I hs
        _ = ‖I.jVec‖ * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    · have hs : g - 2 ≤ 0 := by linarith
      rw [max_eq_left hs, I.hsemi_zero, ContinuousLinearMap.id_apply]
      have hexp1 : 1 ≤ Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc
        ‖v‖ ≤ I.C_mom := hv
        _ ≤ M_vec := le_max_left _ _
        _ = M_vec * 1 := (mul_one _).symm
        _ ≤ M_vec * (Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g))) :=
          mul_le_mul_of_nonneg_left hexp1 hM_vec
        _ = M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g)) := by ring
  have hbound :
      ∀ (x : Fin 4 → EuclideanSpace ℝ (Fin (d_sp + 1)))
        (u : EuclideanSpace ℝ (Fin (d_sp + 1))) (t : Fin 4 → ℝ),
        IsProjOrder x u t →
        |I.U_j x| ≤
          C_main * (1 + diam4 x) ^ 2 *
            Real.exp (-(I.mBar * ((t 1 - t 0) + (t 3 - t 2)) + 2 * I.m * (t 2 - t 1))) := by
    intro x u t ⟨hu, ht01, ht12, ht23, σ, hσ⟩
    set d := diam4 x
    have hd : 0 ≤ d := diam4_nonneg x
    set D := 1 + d
    have hD1 : 1 ≤ D := by linarith
    have hD2 : 1 ≤ D ^ 2 := by nlinarith
    set g1 := t 1 - t 0
    set g2 := t 2 - t 1
    set g3 := t 3 - t 2
    have hg1 : 0 ≤ g1 := sub_nonneg.mpr ht01
    have hg2 : 0 ≤ g2 := sub_nonneg.mpr ht12
    have hg3 : 0 ≤ g3 := sub_nonneg.mpr ht23
    set E_tgt := Real.exp (-(I.mBar * (g1 + g3) + 2 * I.m * g2))
    have hE_tgt : 0 < E_tgt := Real.exp_pos _
    have hD2E : 0 ≤ D ^ 2 * E_tgt := by positivity
    have hsum_le_d : g1 + g2 + g3 ≤ d := by
      have h1 : t 3 - t 0 ≤ d := by
        rw [hσ 3, hσ 0]
        exact le_trans (le_abs_self _) (proj_diff_le_diam4 x u hu (σ 3) (σ 0))
      linarith
    have hexp_clip_le : Real.exp (-(3 * I.m * D)) ≤ E_tgt := by
      apply Real.exp_le_exp.mpr
      nlinarith [I.hmBar_hi, I.hm]
    set P0123 := I.covJ (x (σ 0)) (x (σ 1)) * I.covJ (x (σ 2)) (x (σ 3))
    set P0213 := I.covJ (x (σ 0)) (x (σ 2)) * I.covJ (x (σ 1)) (x (σ 3))
    set P0312 := I.covJ (x (σ 0)) (x (σ 3)) * I.covJ (x (σ 1)) (x (σ 2))
    have hUj_perm : I.U_j x = I.E4 x - P0123 - P0213 - P0312 := by
      unfold DecayInputs.U_j
      have hperm := three_pairings_perm_eq I.covJ I.hcovJ_symm x σ
      linarith
    have hdist : ∀ i j : Fin 4, t j - t i ≤ ‖x (σ j) - x (σ i)‖ := by
      intro i j
      rw [hσ j, hσ i, ← inner_sub_right]
      calc
        inner ℝ u (x (σ j) - x (σ i)) ≤ |inner ℝ u (x (σ j) - x (σ i))| := le_abs_self _
        _ ≤ ‖u‖ * ‖x (σ j) - x (σ i)‖ := abs_real_inner_le_norm _ _
        _ = ‖x (σ j) - x (σ i)‖ := by rw [hu, one_mul]
    have hcov_pair : ∀ i j : Fin 4,
        |I.covJ (x (σ i)) (x (σ j))| ≤ C2 * Real.exp (-(I.mBar * (t j - t i))) := by
      intro i j
      calc
        |I.covJ (x (σ i)) (x (σ j))|
            ≤ C2 * Real.exp (-(I.mBar * ‖x (σ i) - x (σ j)‖)) := hcov (x (σ i)) (x (σ j))
        _ = C2 * Real.exp (-(I.mBar * ‖x (σ j) - x (σ i)‖)) := by rw [norm_sub_rev]
        _ ≤ C2 * Real.exp (-(I.mBar * (t j - t i))) := by
          apply mul_le_mul_of_nonneg_left _ hC2
          apply Real.exp_le_exp.mpr
          nlinarith [hdist i j]
    have hcross1 : |P0213| ≤ C2 ^ 2 * E_tgt := by
      rw [abs_mul]
      calc
        |I.covJ (x (σ 0)) (x (σ 2))| * |I.covJ (x (σ 1)) (x (σ 3))|
            ≤ (C2 * Real.exp (-(I.mBar * (t 2 - t 0)))) *
              (C2 * Real.exp (-(I.mBar * (t 3 - t 1)))) :=
              mul_le_mul (hcov_pair 0 2) (hcov_pair 1 3) (abs_nonneg _)
                (mul_nonneg hC2 (Real.exp_nonneg _))
        _ = C2 ^ 2 * Real.exp (-(I.mBar * ((t 2 - t 0) + (t 3 - t 1)))) := by
          rw [sq]; ring_nf; rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C2 ^ 2 * E_tgt := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg C2)
          apply Real.exp_le_exp.mpr
          nlinarith [I.hmBar_lo]
    have hcross2 : |P0312| ≤ C2 ^ 2 * E_tgt := by
      rw [abs_mul]
      calc
        |I.covJ (x (σ 0)) (x (σ 3))| * |I.covJ (x (σ 1)) (x (σ 2))|
            ≤ (C2 * Real.exp (-(I.mBar * (t 3 - t 0)))) *
              (C2 * Real.exp (-(I.mBar * (t 2 - t 1)))) :=
              mul_le_mul (hcov_pair 0 3) (hcov_pair 1 2) (abs_nonneg _)
                (mul_nonneg hC2 (Real.exp_nonneg _))
        _ = C2 ^ 2 * Real.exp (-(I.mBar * ((t 3 - t 0) + (t 2 - t 1)))) := by
          rw [sq]; ring_nf; rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C2 ^ 2 * E_tgt := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg C2)
          apply Real.exp_le_exp.mpr
          nlinarith [I.hmBar_lo]
    have hP0123_raw : |P0123| ≤ C2 ^ 2 * Real.exp (-(I.mBar * (g1 + g3))) := by
      rw [abs_mul]
      calc
        |I.covJ (x (σ 0)) (x (σ 1))| * |I.covJ (x (σ 2)) (x (σ 3))|
            ≤ (C2 * Real.exp (-(I.mBar * g1))) * (C2 * Real.exp (-(I.mBar * g3))) :=
              mul_le_mul (hcov_pair 0 1) (hcov_pair 2 3) (abs_nonneg _)
                (mul_nonneg hC2 (Real.exp_nonneg _))
        _ = C2 ^ 2 * Real.exp (-(I.mBar * (g1 + g3))) := by
          rw [sq]; ring_nf; rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hclip_err : |I.E4 x - I.E4_clip u D x| ≤ Kclip * D ^ 2 * E_tgt := by
      rcases hclip D hD1 with ⟨t0, ht0, hct⟩
      have h1 : |I.E4 x - I.E4_clip u D x| ≤ Kclip * E_tgt :=
        le_trans (I.hE4_clip_err u D x hu hD1 t0 ht0)
          (le_trans hct (mul_le_mul_of_nonneg_left hexp_clip_le hKclip))
      exact le_trans h1 (mul_le_mul_D2 hKclip hD2 hE_tgt.le)
    have hE4_le_exp4m : 1 ≤ Real.exp (4 * I.m) := Real.one_le_exp (by linarith [I.hm])
    have hcross_D2 : |P0213| + |P0312| ≤ 2 * C2 ^ 2 * Real.exp (4 * I.m) * D ^ 2 * E_tgt := by
      have h1 : |P0213| + |P0312| ≤ 2 * C2 ^ 2 * E_tgt := by linarith
      have h2 : 2 * C2 ^ 2 * E_tgt ≤ 2 * C2 ^ 2 * Real.exp (4 * I.m) * E_tgt := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * C2 ^ 2) hE4_le_exp4m) hE_tgt.le
        simpa [mul_assoc] using this
      exact le_trans (le_trans h1 h2) (mul_le_mul_D2 (by positivity) hD2 hE_tgt.le)
    by_cases hg2_le : g2 ≤ 2
    · have hP0123 : |P0123| ≤ C2 ^ 2 * Real.exp (4 * I.m) * D ^ 2 * E_tgt := by
        have h1 : |P0123| ≤ C2 ^ 2 * Real.exp (4 * I.m) * E_tgt := by
          refine le_trans hP0123_raw ?_
          rw [mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg C2)
          apply Real.exp_le_exp.mpr
          nlinarith [I.hm]
        exact le_trans h1 (mul_le_mul_D2 (by positivity) hD2 hE_tgt.le)
      have hE4_bound : |I.E4 x| ≤ (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * D ^ 2 * E_tgt := by
        by_cases hcut : 2 < g1 ∨ 2 < g3
        · rcases I.hMarkov_no_g2 x u t D ⟨hu, ht01, ht12, ht23, σ, hσ⟩ hD1 hg2_le hcut with
            ⟨uL, vR, B, huL, hvR, hcut1, hcut3, hB, hE4c⟩
          have hL := houter g1 uL hg1 huL hcut1
          have hR := houter g3 vR hg3 hvR hcut3
          have hclip_val : |I.E4_clip u D x| ≤ M_vec ^ 2 * E_pad * D ^ 2 * E_tgt := by
            rw [hE4c]
            have h1 :
                |(inner ℂ (I.semigroup (max 0 (g1 - 2)) uL)
                  (B (I.semigroup (max 0 (g3 - 2)) vR))).re|
                ≤ ‖I.semigroup (max 0 (g1 - 2)) uL‖ *
                  ‖B (I.semigroup (max 0 (g3 - 2)) vR)‖ :=
              le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm _ _)
            have h2 := hB (I.semigroup (max 0 (g3 - 2)) vR)
            have h3 :
                ‖I.semigroup (max 0 (g1 - 2)) uL‖ *
                  (D ^ 2 * ‖I.semigroup (max 0 (g3 - 2)) vR‖)
                ≤ (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g1))) *
                  (D ^ 2 * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g3)))) :=
              mul_le_mul hL (mul_le_mul_of_nonneg_left hR (sq_nonneg D))
                (mul_nonneg (sq_nonneg D) (norm_nonneg _)) (by positivity)
            have h4 :
                (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g1))) *
                  (D ^ 2 * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g3))))
                = M_vec ^ 2 * D ^ 2 * (Real.exp (4 * I.mBar) * Real.exp (-(I.mBar * (g1 + g3)))) := by
              have ha1 : Real.exp (2 * I.mBar) * Real.exp (2 * I.mBar) = Real.exp (4 * I.mBar) := by
                rw [← Real.exp_add]; ring_nf
              have ha2 : Real.exp (-(I.mBar * g1)) * Real.exp (-(I.mBar * g3)) =
                  Real.exp (-(I.mBar * (g1 + g3))) := by
                rw [← Real.exp_add]; ring_nf
              calc
                (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g1))) *
                  (D ^ 2 * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g3))))
                    = M_vec ^ 2 * D ^ 2 * ((Real.exp (2 * I.mBar) * Real.exp (2 * I.mBar)) *
                        (Real.exp (-(I.mBar * g1)) * Real.exp (-(I.mBar * g3)))) := by ring
                _ = M_vec ^ 2 * D ^ 2 * (Real.exp (4 * I.mBar) * Real.exp (-(I.mBar * (g1 + g3)))) := by
                  rw [ha1, ha2]
            have h5 : Real.exp (4 * I.mBar) * Real.exp (-(I.mBar * (g1 + g3))) ≤ E_pad * E_tgt := by
              dsimp [E_pad, E_tgt]
              rw [← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith [I.hm]
            calc
              |(inner ℂ (I.semigroup (max 0 (g1 - 2)) uL)
                  (B (I.semigroup (max 0 (g3 - 2)) vR))).re|
                  ≤ ‖I.semigroup (max 0 (g1 - 2)) uL‖ *
                      (D ^ 2 * ‖I.semigroup (max 0 (g3 - 2)) vR‖) :=
                    le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
              _ ≤ M_vec ^ 2 * D ^ 2 * (Real.exp (4 * I.mBar) * Real.exp (-(I.mBar * (g1 + g3)))) :=
                le_trans h3 h4.le
              _ ≤ M_vec ^ 2 * D ^ 2 * (E_pad * E_tgt) :=
                mul_le_mul_of_nonneg_left h5 (by positivity)
              _ = M_vec ^ 2 * E_pad * D ^ 2 * E_tgt := by ring
          have htri : |I.E4 x| ≤ |I.E4 x - I.E4_clip u D x| + |I.E4_clip u D x| := by
            simpa using abs_add_le (I.E4 x - I.E4_clip u D x) (I.E4_clip u D x)
          have hsum_c : (Kclip + M_vec ^ 2 * E_pad) * (D ^ 2 * E_tgt) ≤
              (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * (D ^ 2 * E_tgt) := by
            apply mul_le_mul_of_nonneg_right _ hD2E
            have h1 : 0 ≤ I.C_mom * E_pad := mul_nonneg I.hC_mom.le hE_pad0
            have h2 : 0 ≤ M_vec ^ 2 * E_pad := mul_nonneg (sq_nonneg _) hE_pad0
            linarith
          have hrew1 : Kclip * D ^ 2 * E_tgt + M_vec ^ 2 * E_pad * D ^ 2 * E_tgt =
              (Kclip + M_vec ^ 2 * E_pad) * (D ^ 2 * E_tgt) := by ring
          have hrew2 : (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * D ^ 2 * E_tgt =
              (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * (D ^ 2 * E_tgt) := by ring
          linarith
        · have hg1_le : g1 ≤ 2 := by by_contra h; exact hcut (Or.inl (lt_of_not_ge h))
          have hg3_le : g3 ≤ 2 := by by_contra h; exact hcut (Or.inr (lt_of_not_ge h))
          have h1 : 1 ≤ E_pad * E_tgt := by
            dsimp [E_pad, E_tgt]
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith [I.hm, hmBar_pos])
          have hE4u : |I.E4 x| ≤ I.C_mom * E_pad * D ^ 2 * E_tgt := by
            have h2 : |I.E4 x| ≤ I.C_mom * E_pad * E_tgt := by
              calc
                |I.E4 x| ≤ I.C_mom := I.hE4_unif x
                _ = I.C_mom * 1 := (mul_one _).symm
                _ ≤ I.C_mom * (E_pad * E_tgt) := mul_le_mul_of_nonneg_left h1 I.hC_mom.le
                _ = I.C_mom * E_pad * E_tgt := by ring
            exact le_trans h2 (mul_le_mul_D2 (mul_nonneg I.hC_mom.le hE_pad0) hD2 hE_tgt.le)
          have h2 : I.C_mom * E_pad * (D ^ 2 * E_tgt) ≤
              (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * (D ^ 2 * E_tgt) := by
            apply mul_le_mul_of_nonneg_right _ hD2E
            have : 0 ≤ 2 * M_vec ^ 2 * E_pad := mul_nonneg (by positivity) hE_pad0
            linarith
          have hrew1 : I.C_mom * E_pad * D ^ 2 * E_tgt = I.C_mom * E_pad * (D ^ 2 * E_tgt) := by ring
          have hrew2 : (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * D ^ 2 * E_tgt =
              (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * (D ^ 2 * E_tgt) := by ring
          linarith
      have htri : |I.U_j x| ≤ |I.E4 x| + |P0123| + (|P0213| + |P0312|) := by
        rw [hUj_perm]
        have h1 := abs_sub (I.E4 x - P0123 - P0213) P0312
        have h2 := abs_sub (I.E4 x - P0123) P0213
        have h3 := abs_sub (I.E4 x) P0123
        linarith
      have hsum_all :
          (2 * Kclip + I.C_mom * E_pad + 2 * M_vec ^ 2 * E_pad) * D ^ 2 * E_tgt +
          C2 ^ 2 * Real.exp (4 * I.m) * D ^ 2 * E_tgt +
          2 * C2 ^ 2 * Real.exp (4 * I.m) * D ^ 2 * E_tgt = C_main * D ^ 2 * E_tgt := by
        dsimp [C_main]; ring
      linarith
    · have hg2_gt : 2 < g2 := lt_of_not_ge hg2_le
      rcases I.hMarkov_with_g2 x u t D σ hu ht01 ht12 ht23 hσ hD1 hg2_gt with
        ⟨uL, vR, B2, B3, huL, hvR, hcut1, hcut3, hB2, hB3, hwL_even, hwR_even, hE4c⟩
      set wL := B2 (I.semigroup (max 0 (g1 - 2)) uL)
      set wR := B3 (I.semigroup (max 0 (g3 - 2)) vR)
      set wR_perp := wR - (inner ℂ I.vac wR) • I.vac
      have hwR_perp_orth : inner ℂ I.vac wR_perp = 0 := by
        dsimp [wR_perp]
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, I.hvac_norm]
        simp
      have hwR_perp_even : I.flip wR_perp = wR_perp := by
        dsimp [wR_perp]
        rw [map_sub, map_smul, hwR_even, I.hflip_vac]
      have hwR_perp_norm : ‖wR_perp‖ ≤ 2 * ‖wR‖ := by
        dsimp [wR_perp]
        have h1 : ‖wR - (inner ℂ I.vac wR) • I.vac‖ ≤ ‖wR‖ + ‖(inner ℂ I.vac wR) • I.vac‖ :=
          norm_sub_le _ _
        have h2 : ‖(inner ℂ I.vac wR) • I.vac‖ ≤ ‖wR‖ := by
          rw [norm_smul, I.hvac_norm, mul_one]
          calc
            ‖inner ℂ I.vac wR‖ ≤ ‖I.vac‖ * ‖wR‖ := norm_inner_le_norm _ _
            _ = ‖wR‖ := by rw [I.hvac_norm, one_mul]
        linarith
      have hsub_id :
          inner ℂ wL (I.semigroup (g2 - 2) wR) - inner ℂ wL I.vac * inner ℂ I.vac wR =
          inner ℂ wL (I.semigroup (g2 - 2) wR_perp) := by
        dsimp [wR_perp]
        rw [map_sub, map_smul, I.hsemi_vac (g2 - 2) (by linarith), inner_sub_right, inner_smul_right]
        ring
      have hgap := I.heven_gap (g2 - 2) (by linarith) wR_perp hwR_perp_even hwR_perp_orth
      have hL := houter g1 uL hg1 huL hcut1
      have hR := houter g3 vR hg3 hvR hcut3
      have hwL_n : ‖wL‖ ≤ D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g1))) :=
        le_trans (hB2 _) (mul_le_mul_of_nonneg_left hL (by linarith))
      have hwR_n : ‖wR‖ ≤ D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g3))) :=
        le_trans (hB3 _) (mul_le_mul_of_nonneg_left hR (by linarith))
      have hcov_clip_err : |P0123 - I.covJ_clip u D x| ≤ Kclip * D ^ 2 * E_tgt := by
        rcases hclip D hD1 with ⟨t0, ht0, hct⟩
        have h1 : |P0123 - I.covJ_clip u D x| ≤ Kclip * E_tgt :=
          le_trans (I.hcovJ_clip_err u t D x σ hu ht01 ht12 ht23 hσ hD1 hg2_gt t0 ht0)
            (le_trans hct (mul_le_mul_of_nonneg_left hexp_clip_le hKclip))
        exact le_trans h1 (mul_le_mul_D2 hKclip hD2 hE_tgt.le)
      have hS_clip : |I.E4_clip u D x - I.covJ_clip u D x| ≤ 2 * M_vec ^ 2 * E_pad * D ^ 2 * E_tgt := by
        rw [hE4c, hsub_id]
        have h1 : |(inner ℂ wL (I.semigroup (g2 - 2) wR_perp)).re| ≤
            ‖wL‖ * ‖I.semigroup (g2 - 2) wR_perp‖ :=
          le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm _ _)
        have h2 : ‖I.semigroup (g2 - 2) wR_perp‖ ≤
            2 * Real.exp (4 * I.m) * Real.exp (-(2 * I.m * g2)) * ‖wR‖ := by
          calc
            ‖I.semigroup (g2 - 2) wR_perp‖
                ≤ Real.exp (-(2 * I.m * (g2 - 2))) * ‖wR_perp‖ := by
                  simpa [neg_mul] using hgap
            _ ≤ Real.exp (-(2 * I.m * (g2 - 2))) * (2 * ‖wR‖) :=
              mul_le_mul_of_nonneg_left hwR_perp_norm (Real.exp_nonneg _)
            _ = 2 * (Real.exp (4 * I.m) * Real.exp (-(2 * I.m * g2))) * ‖wR‖ := by
              rw [← Real.exp_add]; ring_nf
            _ = 2 * Real.exp (4 * I.m) * Real.exp (-(2 * I.m * g2)) * ‖wR‖ := by ring
        have h3 : ‖wL‖ * (2 * Real.exp (4 * I.m) * Real.exp (-(2 * I.m * g2)) * ‖wR‖) ≤
            (D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g1)))) *
            (2 * Real.exp (4 * I.m) * Real.exp (-(2 * I.m * g2)) *
             (D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g3))))) := by
          apply mul_le_mul hwL_n
          · exact mul_le_mul_of_nonneg_left hwR_n (by positivity)
          · positivity
          · positivity
        have h4 :
            (D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g1)))) *
            (2 * Real.exp (4 * I.m) * Real.exp (-(2 * I.m * g2)) *
             (D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g3)))))
            = 2 * M_vec ^ 2 * E_pad * D ^ 2 * E_tgt := by
          dsimp [E_pad, E_tgt]
          have ha1 : Real.exp (2 * I.mBar) * Real.exp (2 * I.mBar) * Real.exp (4 * I.m) =
              Real.exp (4 * I.mBar + 4 * I.m) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          have ha2 : Real.exp (-(I.mBar * g1)) * Real.exp (-(I.mBar * g3)) *
              Real.exp (-(2 * I.m * g2)) = Real.exp (-(I.mBar * (g1 + g3) + 2 * I.m * g2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          calc
            (D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g1)))) *
              (2 * Real.exp (4 * I.m) * Real.exp (-(2 * I.m * g2)) *
               (D * (M_vec * Real.exp (2 * I.mBar) * Real.exp (-(I.mBar * g3)))))
                = 2 * M_vec ^ 2 * D ^ 2 *
                    (Real.exp (2 * I.mBar) * Real.exp (2 * I.mBar) * Real.exp (4 * I.m)) *
                    (Real.exp (-(I.mBar * g1)) * Real.exp (-(I.mBar * g3)) *
                      Real.exp (-(2 * I.m * g2))) := by ring
            _ = 2 * M_vec ^ 2 * E_pad * D ^ 2 * E_tgt := by
              rw [ha1, ha2]; dsimp [E_pad, E_tgt]; ring
        exact le_trans (le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (le_trans h3 h4.le)
      have htri : |I.U_j x| ≤
          |I.E4 x - I.E4_clip u D x| + |I.E4_clip u D x - I.covJ_clip u D x| +
          |P0123 - I.covJ_clip u D x| + (|P0213| + |P0312|) := by
        rw [hUj_perm]
        have h1 : I.E4 x - P0123 - P0213 - P0312 =
            (I.E4 x - I.E4_clip u D x) + (I.E4_clip u D x - I.covJ_clip u D x) -
            (P0123 - I.covJ_clip u D x) - P0213 - P0312 := by ring
        rw [h1]
        have ha := abs_sub ((I.E4 x - I.E4_clip u D x) + (I.E4_clip u D x - I.covJ_clip u D x) -
            (P0123 - I.covJ_clip u D x) - P0213) P0312
        have hb := abs_sub ((I.E4 x - I.E4_clip u D x) + (I.E4_clip u D x - I.covJ_clip u D x) -
            (P0123 - I.covJ_clip u D x)) P0213
        have hc := abs_sub ((I.E4 x - I.E4_clip u D x) + (I.E4_clip u D x - I.covJ_clip u D x))
            (P0123 - I.covJ_clip u D x)
        have hd := abs_add_le (I.E4 x - I.E4_clip u D x) (I.E4_clip u D x - I.covJ_clip u D x)
        linarith
      have hsum_le :
          (2 * Kclip + 2 * M_vec ^ 2 * E_pad + 2 * C2 ^ 2 * Real.exp (4 * I.m)) * (D ^ 2 * E_tgt) ≤
            C_main * (D ^ 2 * E_tgt) := by
        apply mul_le_mul_of_nonneg_right _ hD2E
        dsimp [C_main]
        have h1 : 0 ≤ C2 ^ 2 * Real.exp (4 * I.m) := by positivity
        have h2 : 0 ≤ I.C_mom * E_pad := mul_nonneg I.hC_mom.le hE_pad0
        linarith
      have hrew1 : Kclip * D ^ 2 * E_tgt + 2 * M_vec ^ 2 * E_pad * D ^ 2 * E_tgt +
          Kclip * D ^ 2 * E_tgt + 2 * C2 ^ 2 * Real.exp (4 * I.m) * D ^ 2 * E_tgt =
          (2 * Kclip + 2 * M_vec ^ 2 * E_pad + 2 * C2 ^ 2 * Real.exp (4 * I.m)) * (D ^ 2 * E_tgt) := by ring
      have hrew2 : C_main * D ^ 2 * E_tgt = C_main * (D ^ 2 * E_tgt) := by ring
      linarith
  refine ⟨C_main, hC_main, hbound, ?_⟩
  intro x
  have : NeZero (d_sp + 1) := ⟨Nat.succ_ne_zero d_sp⟩
  rcases exists_diametral_proj x with ⟨u, t, hord, hsum⟩
  have hb := hbound x u t hord
  refine le_trans hb ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC_main (sq_nonneg _))
  apply Real.exp_le_exp.mpr
  have hg1 : 0 ≤ t 1 - t 0 := sub_nonneg.mpr hord.2.1
  have hg3 : 0 ≤ t 3 - t 2 := sub_nonneg.mpr hord.2.2.2.1
  have h1 : 2 * I.m * ((t 1 - t 0) + (t 3 - t 2)) ≤ I.mBar * ((t 1 - t 0) + (t 3 - t 2)) :=
    mul_le_mul_of_nonneg_right I.hmBar_lo.le (add_nonneg hg1 hg3)
  rw [← hsum]
  linarith

end HardDiskScattering.Proofs
