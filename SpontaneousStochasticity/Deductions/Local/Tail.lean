module

public import SpontaneousStochasticity.Deductions.Local.Shell
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section5.Support.EssentialSupremum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Summation of the normalized shell moments above a Whitney cell -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Homogenization.Book.Ch02 Algsuperdiff.Section3
open Homogenization MeasureTheory BlockExpansion ABKHomogenization Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

open CoarseObservables
noncomputable section

private def upperShellRatio : ℝ := (3 : ℝ) ^ (-1 / 2 : ℝ)

private theorem upperShellRatio_nonneg : 0 ≤ upperShellRatio :=
  Real.rpow_nonneg (by norm_num) _

private theorem upperShellRatio_lt_one : upperShellRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem upperShell_weight_le (gamma : ℝ) (hg : gamma ≤ 1 / 32) (n : ℤ) (r : ℕ) :
    (3 : ℝ) ^ n * (3 : ℝ) ^ ((gamma - 1) * ((n + 1 + (r : ℤ) : ℤ) : ℝ)) ≤
      (3 : ℝ) ^ (gamma * (n : ℝ)) * upperShellRatio ^ r := by
  dsimp only [upperShellRatio]
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_intCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have h := mul_nonneg (show 0 ≤ (1 : ℝ) / 2 - gamma by linarith only [hg]) hr
  nlinarith only [h, hg]

def weightedUpperShell (n : ℤ) (z : Vec d) (r : ℕ) (j : ShellSequence d) : ℝ :=
  (3 : ℝ) ^ n * upperShellGauge n z r j

private theorem weightedUpperShell_nonneg (n : ℤ) (z : Vec d) (r : ℕ) (j : ShellSequence d) :
    0 ≤ weightedUpperShell n z r j := mul_nonneg (by positivity) (upperShellGauge_nonneg n z r j)

private theorem weightedUpperShell_measurable (n : ℤ) (z : Vec d) (r : ℕ) :
    Measurable (weightedUpperShell n z r) :=
  measurable_const.mul (upperShellGauge_measurable n z r)

private theorem weightedUpperShell_eLpNorm' {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (hg : 0 < γ) (hc : 0 < cstar) (hgam : γ ≤ 1 / 32)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (size : ∀ (ν : Set.Ioi (0 : ℝ)) (m : ℤ), (effectiveDiffusivity P hP m ν : ℝ) ≤
      2 * Real.sqrt (ν.1 ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2*γ*m)))
    (hstep : ∀ (ν : Set.Ioi (0 : ℝ)) (m j : ℤ), j ≤ m + 5 → ∀ z : Vec d,
      Moment P p (C * Real.sqrt (p * γ)) (derivativeSize hP ν m 1 (cube z j)))
    (n : ℤ) (z : Vec d) (r : ℕ) :
    eLpNorm' (weightedUpperShell n z r) p P.toMeasure ≤
      ENNReal.ofReal (12 * C * Real.sqrt cstar * Real.sqrt p *
        (3 : ℝ) ^ (γ * (n : ℝ)) * upperShellRatio ^ r) := by
  let m := n + (r : ℤ)
  let A := Real.sqrt (cstar / γ) * (3 : ℝ) ^ (γ * (m : ℝ))
  have hA : 0 < A := by unfold A; positivity
  let ν : Set.Ioi (0 : ℝ) := ⟨A, hA⟩
  let σ := (effectiveDiffusivity P hP m ν : ℝ)
  have hs : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hu : σ ≤ 4 * A := by
    have h := size ν m
    rw [← rate_profile_sq _ _ hg hc] at h
    apply h.trans
    change 2 * Real.sqrt (A ^ 2 + A ^ 2) ≤ 4 * A
    rw [show 4 * A = 2 * (2 * A) by ring]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) (by norm_num)
  let B := σ * ((3 : ℝ) ^ n / (3 : ℝ) ^ m)
  have hB : 0 < B := by unfold B; positivity
  let X := derivativeSize hP ν m 1 (cube z (n+1))
  have hx := hstep ν m (n+1) (by unfold m; omega) z
  have hle (j : ShellSequence d) :
      ‖weightedUpperShell n z r j‖ₑ ≤ ENNReal.ofReal (B * 3) * ‖X j‖ₑ := by
    have e : increment hP ν m 1 j = σ⁻¹ • (j (m+1) : Vec d → Mat d) := by
      funext x
      simp only [increment, Blocks.normalizedUpperBlock, finiteShellIncrement_apply, add_zero,
        show Finset.Ioc m (m+1) = {m+1} by ext; simp; omega, Finset.sum_singleton]
      rfl
    have h := shellGauge n z r j σ⁻¹ (by positivity)
    change _ ≤ ENNReal.ofReal 3 * forcingHolderGauge m 1 _ (σ⁻¹ • (j (m+1) : Vec d → Mat d)) at h
    rw [← e] at h
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (weightedUpperShell_nonneg _ _ _ _),
      enorm_eq_self]
    have hn := upperShellGauge_nonneg n z r j
    have eq : weightedUpperShell n z r j =
        B * (σ⁻¹ * ((3 : ℝ)^m * upperShellGauge n z r j)) := by
      unfold B weightedUpperShell
      field_simp
    rw [eq, ENNReal.ofReal_mul hB.le, ENNReal.ofReal_mul hB.le, mul_assoc]
    exact mul_le_mul_right h _
  have hp0 := zero_lt_one.trans_le hp
  have ee := eLpNorm_eq_eLpNorm' (f := weightedUpperShell n z r) (μ := P.toMeasure) (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at ee
  rw [← ee (weightedUpperShell_measurable n z r).aestronglyMeasurable]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
    (weightedUpperShell_measurable n z r).aestronglyMeasurable (Filter.Eventually.of_forall hle)).trans ?_
  refine (mul_le_mul_right (show eLpNorm X (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (p * γ)) from hx) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B * 3)]
  apply ENNReal.ofReal_le_ofReal
  have hb : (3 : ℝ) ^ (γ * (m : ℝ)) * ((3 : ℝ)^n / (3 : ℝ)^m) ≤
      (3 : ℝ) ^ (γ * (n : ℝ)) * upperShellRatio ^ r := by
    dsimp [upperShellRatio, m]
    rw [div_eq_mul_inv, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hgam (Nat.cast_nonneg (α := ℝ) r)]
  dsimp only [B]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)) (by positivity)).trans ?_
  dsimp only [A]
  rw [Real.sqrt_mul hp0.le, Real.sqrt_div hc.le]
  have hsq := Real.sqrt_pos.mpr hg
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 12 * C * Real.sqrt cstar * Real.sqrt p)).trans_eq (by ring))
  field_simp
  ring_nf
  exact le_rfl
private theorem upperShell_partial_moment {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (hg : 0 < γ) (hc : 0 < cstar) (hgam : γ ≤ 1 / 32)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (size : ∀ (ν : Set.Ioi (0 : ℝ)) (m : ℤ), (effectiveDiffusivity P hP m ν : ℝ) ≤
      2 * Real.sqrt (ν.1 ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2*γ*m)))
    (hstep : ∀ (ν : Set.Ioi (0 : ℝ)) (m j : ℤ), j ≤ m + 5 → ∀ z : Vec d,
      Moment P p (C * Real.sqrt (p * γ)) (derivativeSize hP ν m 1 (cube z j)))
    (n : ℤ) (z : Vec d) (N : ℕ) :
    (∫⁻ j : ShellSequence d, (ENNReal.ofReal (∑ r ∈ Finset.range N,
      weightedUpperShell n z r j)) ^ p ∂P.toMeasure) ≤
      ENNReal.ofReal ((12 * C * Real.sqrt cstar) * (1 - upperShellRatio)⁻¹ * Real.sqrt p *
        (3 : ℝ) ^ (γ * (n : ℝ))) ^ p := by
  let A := (12 * C * Real.sqrt cstar) * Real.sqrt p * (3 : ℝ) ^ (γ * (n : ℝ))
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hp0 := zero_lt_one.trans_le hp
  have hgeom : ∑ r ∈ Finset.range N, upperShellRatio ^ r ≤ (1 - upperShellRatio)⁻¹ := by
    rw [← tsum_geometric_of_lt_one upperShellRatio_nonneg upperShellRatio_lt_one]
    exact (summable_geometric_of_lt_one upperShellRatio_nonneg upperShellRatio_lt_one).sum_le_tsum
      _ (fun r _ => pow_nonneg upperShellRatio_nonneg _)
  have hfs := eLpNorm'_sum_le (μ := P.toMeasure)
    (s := Finset.range N) (f := weightedUpperShell n z)
    (fun r _ => (weightedUpperShell_measurable n z r).aestronglyMeasurable) hp
  have hs : (∑ r ∈ Finset.range N, eLpNorm' (weightedUpperShell n z r) p P.toMeasure) ≤
      ENNReal.ofReal (A * (1 - upperShellRatio)⁻¹) := by
    calc
      _ ≤ ∑ r ∈ Finset.range N, ENNReal.ofReal (A * upperShellRatio ^ r) :=
        Finset.sum_le_sum fun r _ => weightedUpperShell_eLpNorm' hP hg hc hgam hp hC size hstep n z r
      _ = ENNReal.ofReal (A * ∑ r ∈ Finset.range N, upperShellRatio ^ r) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          (fun r _ => mul_nonneg hA (pow_nonneg upperShellRatio_nonneg _))]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom hA)
  have hroot := (eLpNorm'_eq_lintegral_enorm _ _ _).symm.trans_le (hfs.trans hs)
  have hint := ENNReal.rpow_le_rpow hroot hp0.le
  rw [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at hint
  have hsum (j : ShellSequence d) :
      0 ≤ ∑ r ∈ Finset.range N, weightedUpperShell n z r j :=
    Finset.sum_nonneg fun r _ => weightedUpperShell_nonneg n z r j
  simp only [Finset.sum_apply] at hint
  calc
    _ = ∫⁻ j : ShellSequence d, ‖∑ r ∈ Finset.range N, weightedUpperShell n z r j‖ₑ ^ p
        ∂P.toMeasure := by
      apply lintegral_congr
      intro j
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hsum j)]
    _ ≤ _ := by
      refine hint.trans_eq ?_
      congr 2
      dsimp only [A]
      ring

private theorem upperShell_raw_moment {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (hg : 0 < γ) (hc : 0 < cstar) (hgam : γ ≤ 1 / 32)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (size : ∀ (ν : Set.Ioi (0 : ℝ)) (m : ℤ), (effectiveDiffusivity P hP m ν : ℝ) ≤
      2 * Real.sqrt (ν.1 ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2*γ*m)))
    (hstep : ∀ (ν : Set.Ioi (0 : ℝ)) (m j : ℤ), j ≤ m + 5 → ∀ z : Vec d,
      Moment P p (C * Real.sqrt (p * γ)) (derivativeSize hP ν m 1 (cube z j)))
    (hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d γ)
    (n : ℤ) (z : Vec d) :
    (∫⁻ j : OmegaReg d γ, upperShellSize j n z ^ p
        ∂Measure.comap Subtype.val P.toMeasure) ^ p⁻¹ ≤
      ENNReal.ofReal ((12 * C * Real.sqrt cstar) * (1 - upperShellRatio)⁻¹ * Real.sqrt p *
        (3 : ℝ) ^ (γ * (n : ℝ))) := by
  let mu : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
  let S (N : ℕ) (j : ShellSequence d) := ENNReal.ofReal
    (∑ r ∈ Finset.range N, weightedUpperShell n z r j)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgm : γ < 1 := hgam.trans_lt (by norm_num)
  have hm : ∀ N, Measurable (fun j => S N j ^ p) := fun N =>
    (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun r _ =>
      weightedUpperShell_measurable n z r)).pow_const p
  have hS (j : ShellSequence d) : Monotone (fun N => S N j) := by
    intro N N' hNN'
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNN')
      (fun r _ _ => weightedUpperShell_nonneg n z r j))
  have hmap : Measure.map (Subtype.val : OmegaReg d γ → ShellSequence d) mu =
      P.toMeasure := by
    rw [map_comap_subtype_coe (Model.omegaReg_measurableSet γ)]
    exact Measure.restrict_eq_self_of_ae_mem hreg
  have he : MeasurableEmbedding (Subtype.val : OmegaReg d γ → ShellSequence d) :=
    MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet γ)
  have hb : (∫⁻ j : OmegaReg d γ, upperShellSize j n z ^ p ∂mu) ≤
      ENNReal.ofReal ((12 * C * Real.sqrt cstar) * (1 - upperShellRatio)⁻¹ * Real.sqrt p *
        (3 : ℝ) ^ (γ * (n : ℝ))) ^ p := by
    calc
      _ ≤ ∫⁻ j : OmegaReg d γ, (⨆ N : ℕ, S N j.1) ^ p ∂mu :=
        lintegral_mono fun j => ENNReal.rpow_le_rpow (upperShellSize_le_gaugeSup hgm j n z) hp0.le
      _ = ∫⁻ j : ShellSequence d, (⨆ N : ℕ, S N j) ^ p ∂P.toMeasure := by
        rw [← hmap, he.lintegral_map]
      _ = ⨆ N : ℕ, ∫⁻ j : ShellSequence d, S N j ^ p ∂P.toMeasure := by
        have h (j : ShellSequence d) : (⨆ N : ℕ, S N j) ^ p = ⨆ N : ℕ, S N j ^ p :=
          (ENNReal.orderIsoRpow p hp0).map_iSup _
        simp_rw [h]
        exact lintegral_iSup hm (fun N N' hh j => ENNReal.rpow_le_rpow (hS j hh) hp0.le)
      _ ≤ _ := iSup_le fun N => upperShell_partial_moment hP hg hc hgam hp hC size hstep n z N
  exact (ENNReal.rpow_le_rpow hb (inv_nonneg.mpr hp0.le)).trans_eq (ENNReal.rpow_rpow_inv hp0.ne' _)

/-- Geometric summation of Lemma 4.5 in the normalization of Lemma 3.8. -/
theorem shellBound (shell : shellMomentsStmt) (sc : Scaling) (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∀ (n : ℤ) (z : Vec d) (nu : {v : ℝ // 0 < v}) (p : ℝ), 1 ≤ p →
            (∫⁻ j : OmegaReg d gamma,
              (upperShellSize j n z * ENNReal.ofReal (effectiveDiffusivity P hP n nu : ℝ)⁻¹) ^ p
                ∂Measure.comap Subtype.val P.toMeasure) ^ p⁻¹ ≤
              ENNReal.ofReal (C * Real.sqrt (p * gamma)) := by
  obtain ⟨gD, hgD, _, hsize⟩ := sc d cstar hcstar
  obtain ⟨C, g, hC, hg, hg032, hm⟩ := shell d cstar hd hcstar
  let g0 := min g gD
  have hg0 := lt_min hg hgD
  let K := (12 * C * Real.sqrt cstar) * (1 - upperShellRatio)⁻¹
  have hK : 0 < K := mul_pos (by positivity)
    (inv_pos.mpr (sub_pos.mpr upperShellRatio_lt_one))
  refine ⟨g0, 2 * K / Real.sqrt cstar, hg0, (min_le_left _ _).trans hg032,
    div_pos (mul_pos (by norm_num) hK) (Real.sqrt_pos.2 hcstar), ?_⟩
  intro gamma hgamma hgamma0 P hP n z nu p hp
  have hsmall := hgamma0.trans (min_le_left g gD)
  have hD := hsize gamma hgamma (hgamma0.trans (min_le_right g gD)) P hP
  let σ := (effectiveDiffusivity P hP n nu : ℝ)
  let μ : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  have hs : 0 < σ := (effectiveDiffusivity P hP n nu).2
  have hslo : 1 / 2 * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (n : ℝ)) ≤ σ :=
    (hD n nu).2.2.2.1
  have hp0 := zero_lt_one.trans_le hp
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
      (Model.omegaReg_measure_eq_one P hP)
  have hraw := upperShell_raw_moment hP hgamma hcstar (hsmall.trans hg032) hp hC
    (fun v m => (hD m v).2.1.2 |> (div_le_iff₀ (by have := v.2; positivity)).mp)
    (fun v m j hj y => (hm gamma hgamma hsmall P hP v p hp m 1 j le_rfl
      (by rw [Int.cast_one, one_le_inv₀ hgamma]; exact (hsmall.trans hg032).trans (by norm_num))
      hj y).1) hreg n z
  change (∫⁻ j, upperShellSize j n z ^ p ∂μ) ^ p⁻¹ ≤
    ENNReal.ofReal (K * Real.sqrt p * (3 : ℝ) ^ (gamma * (n : ℝ))) at hraw
  have hfin : (ENNReal.ofReal σ)⁻¹ ^ p ≠ ⊤ := by
    rw [← ENNReal.ofReal_inv_of_pos hs, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hs.le) hp0.le]
    exact ENNReal.ofReal_ne_top
  change (∫⁻ j, (upperShellSize j n z * ENNReal.ofReal σ⁻¹) ^ p ∂μ) ^ p⁻¹ ≤ _
  rw [ENNReal.ofReal_inv_of_pos hs]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_mul_const' _ _ hfin,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le), ENNReal.rpow_rpow_inv hp0.ne']
  refine (mul_le_mul_left hraw _).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_mul' (inv_nonneg.mpr hs.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, div_le_iff₀ hs, Real.sqrt_mul hp0.le]
  have hcoeff : (2 * K / Real.sqrt cstar * (Real.sqrt p * Real.sqrt gamma)) *
      (1 / 2 * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (n : ℝ))) =
      K * Real.sqrt p * (3 : ℝ) ^ (gamma * (n : ℝ)) := by
    rw [Real.sqrt_div hcstar.le]
    field_simp [Real.sqrt_ne_zero'.2 hcstar, Real.sqrt_ne_zero'.2 hgamma]
  rw [← hcoeff]
  exact mul_le_mul_of_nonneg_left hslo (by positivity)

end

end SpontaneousStochasticity.Deductions.Local
