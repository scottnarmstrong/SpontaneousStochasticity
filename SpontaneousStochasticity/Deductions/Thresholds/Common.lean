module

public import SpontaneousStochasticity.Deductions.Thresholds.Viscous
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.PathResults.Diffusive.Comparison
import SpontaneousStochasticity.PathResults.Diffusive.Geometry
import SpontaneousStochasticity.PathResults.Diffusive.Tails
import SpontaneousStochasticity.Sharp.Dyadic.Profile
import SpontaneousStochasticity.Sharp.Dyadic.Rates

/-! # Common constants and the diffusive cube test -/

public section

namespace SpontaneousStochasticity.Deductions.Thresholds

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Algsuperdiff.Section4.Support
open Homogenization MarkovProcess MeasureTheory Set PathResults Gauss Viscous
open scoped ENNReal NNReal

noncomputable section

open PathResults.Diffusive

/-- Lemma 9.3 with the threshold and constants fixed before any limit family. -/
@[expose] def diffusiveBounds {d : ℕ} (hd : 2 ≤ d) {γ cstar : ℝ} (hc : 0 < cstar)
    {P : ProbabilityMeasure (ShellSequence d)} (hg : 0 < γ ∧ γ ≤ 1/32)
    (hP : ShellLaw d γ cstar P) (p : ExitParameters) (C A H : ℝ) : Prop :=
  let S := threshold hP p
  let ℓ := gaussianLogScale γ
  let u₀ := onset p
  ∀ (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 → ∀ n : ℤ,
        ∃ E, amplitude P γ C E ∧ greenEstimates hg hP ν n C E ∧
        ∀ t : ℝ≥0, 0 < t →
          let R := inviscidSpreadingLength hg hc t
          Interfaces.Gauss.isGaussianTimeScale R 0 →
          let a := R^2 / (t : ℝ)
          ∀ s : ℝ≥0, γ * (t : ℝ) / 2 ≤ s → s ≤ t → diffusiveSide γ A a s n →
          |(effectiveDiffusivity P hP n ν : ℝ) - a| ≤ H * Real.sqrt γ * ℓ * a ∧
          (∀ (z : Vec d) (j : OmegaReg d γ),
            S ν (n-1) z j.1 ≤ ENNReal.ofReal u₀ →
            ∀ neg : Bool, ∀ x ∈ openCube z ((3 : ℝ)^(n-2)),
              let v := if neg then Gauge.negateOmegaReg j else j
              (livePathLawFor hd hg v ν x).toMeasure
                {w | ContinuousPath.exitTime (openCube z ((3 : ℝ)^(n-1))) w ≤ (s : ℝ≥0∞)} ≤
                ENNReal.ofReal (γ^4)) ∧
          (∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ 2*a*s →
            Sharp.Spectrum.heatLaw d σ (openCube 0 ((3 : ℝ)^(n-2)))ᶜ ≤ ENNReal.ofReal (γ^4)) ∧
          ∀ (z : Vec d) (neg : Bool), ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
            let Q := openCube z ((3 : ℝ)^n)
            let k := anchoredStream hg ⟨j, hj⟩
            ∃ G, greenDifference Q ν a (if neg then -k else k) G ∧
              greenNorm Q G ≤ ENNReal.ofReal
                (H * (E (signedShift z neg j) + Real.sqrt γ * ℓ) * ℓ * s)

private theorem enlargement (d : ℕ) (B : ℝ) (p : ExitParameters) :
    ∃ A : ℝ, 9 ≤ A ∧ onset p ≤ A^2 ∧ 4 * B ≤ A^2 ∧ 32 * (2 * (d : ℝ) + 4) ≤ A^2 := by
  let M := max (onset p) (max (4 * B) (32 * (2 * (d : ℝ) + 4)))
  let A := max 9 (Real.sqrt M)
  have h : M ≤ A^2 := (Real.sqrt_le_iff.mp (le_max_right 9 (Real.sqrt M))).2
  exact ⟨A, le_max_left _ _, (le_max_left _ _).trans h,
    (le_max_left _ _).trans ((le_max_right _ _).trans h),
    (le_max_right _ _).trans ((le_max_right _ _).trans h)⟩

private theorem cutoff {cstar A B g₁ g₂ g₃ : ℝ} (hc : 0 < cstar) (hA : 9 ≤ A)
    (_hB : 0 < B) (h₁ : 0 < g₁) (h₂ : 0 < g₂) (h₃ : 0 < g₃) :
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ γ : ℝ, 0 < γ → γ ≤ g.1 →
      γ ≤ g₁ ∧ γ ≤ g₂ ∧ γ ≤ g₃ ∧ γ ≤ cstar ∧
      max 1 (2 * Real.log 2 * B) ≤ Threshold.exitThresholdRate γ ∧
      cstar⁻¹ ≤ gaussianLogScale γ ∧ γ * gaussianLogScale γ ≤ 1/20 ∧
      9 * (9*A * Real.sqrt (gaussianLogScale γ)) ≤ γ⁻¹ := by
  obtain ⟨g₄, h₄, hr⟩ := Threshold.exists_exitThresholdRate_ge (max 1 (2 * Real.log 2 * B))
    (by positivity)
  have hg : 0 < min g₁ (min g₂ (min g₃ (min cstar g₄))) :=
    lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min hc h₄)))
  obtain ⟨g, h⟩ := Sharp.Dyadic.threshold cstar (by linarith : 1 ≤ 9*A) hg
  refine ⟨g, fun γ hγ hγ' => ?_⟩
  obtain ⟨hu, hl⟩ := h γ hγ hγ'
  simp only [le_min_iff] at hu
  obtain ⟨u₁, u₂, u₃, uc, u₄⟩ := hu
  exact ⟨u₁, u₂, u₃, uc, hr γ hγ u₄, hl⟩

private theorem time_bounds {γ t s R : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hR : 1 ≤ R) (hlo : γ * t / 2 ≤ s) (hhi : s ≤ t) :
    0 < s ∧ γ ≤ 2 * (R^2/t * s) ∧ R^2/t * s ≤ R^2 := by
  have hp := zero_lt_one.trans_le hR
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlo
  have he : R^2/t * t = R^2 := div_mul_cancel₀ _ ht.ne'
  refine ⟨hs, ?_, (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq he⟩
  calc
    _ ≤ γ * R^2 := le_mul_of_one_le_right hγ.le (one_le_pow₀ hR)
    _ = 2 * (R^2/t * (γ*t/2)) := by field_simp
    _ ≤ _ := by gcongr

private theorem exp_fourth {γ : ℝ} (hγ : 0 < γ) :
    Real.exp (-(4 * gaussianLogScale γ)) ≤ γ^4 := by
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  unfold gaussianLogScale
  norm_num
  linarith only [neg_le_abs (Real.log γ)]

/-- Propositions 3.10 and 7.10 and Lemmas 7.11 and 9.3 with common constants.
The side length absorbs the inverse rate before the final choice of cutoff. -/
theorem common (hExit : cubeExitsStmt) (hGreen : greenCubeStmt) (hLive : viscousLawsStmt) :
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar),
    ∃ (g : Ioc (0 : ℝ) (1/32)) (p : ExitParameters) (c C A H : ℝ),
      0 < c ∧ 0 < C ∧ 1 ≤ A ∧ 0 < H ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d γ cstar P),
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      exitEstimates hd hg hP p c C ∧ viscousBounds hd hg hP p c C ∧
      diffusiveBounds hd hc hg hP p C A H := by
  intro d hd cstar hc
  obtain ⟨g₁, p, c, D, hc', hD, hexit⟩ := hExit d hd cstar hc
  obtain ⟨H, _, hH⟩ := hGreen d hd
  obtain ⟨g₂, M, hM, hgreen⟩ := hH cstar hc
  obtain ⟨g₃, C, hg₃, hC, hdiff⟩ := diffusivity d hc
  let B := max D (max H M)
  have hDB : D ≤ B := le_max_left _ _
  have hHB : H ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : M ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB := hD.trans_le hDB
  let b := min c (min B⁻¹ (B⁻¹ / (2 * onset p)))
  have hb : 0 < b := lt_min hc' (lt_min (inv_pos.mpr hB)
    (div_pos (inv_pos.mpr hB) (mul_pos (by norm_num) (onset_pos p))))
  let U := max B (max (Real.exp (b * onset p)) (onset p + 4))
  have hBU : B ≤ U := le_max_left _ _
  have hU := hB.trans_le hBU
  obtain ⟨A, hA, hu, hAb, hdA⟩ := enlargement d b⁻¹ p
  have hA1 : 1 ≤ A := by linarith only [hA]
  let F := max C (2 * (U+C) * (27*A)^2)
  have hCF : C ≤ F := le_max_left _ _
  obtain ⟨g, hcut⟩ := cutoff hc hA hB g₁.2.1 g₂.2.1 hg₃
  refine ⟨g, p, b, U, A, F, hb, hU, hA1, hC.trans_le hCF, ?_⟩
  intro γ hγ P hP hg
  obtain ⟨u₁, u₂, u₃, hgc, hr, hlog, hsmall, hside⟩ := hcut γ hγ.1 hγ.2
  have hx : exitEstimates hd hg hP p b B :=
    exit_mono (hexit γ ⟨hγ.1, u₁⟩ P hP) hc hD (min_le_left _ _) hDB
  have hv := viscous (U := U) hx hb hB ((min_le_right _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_right _ _).trans hr)
    ((le_max_left _ _).trans hr) (by exact (le_max_left _ _).trans (le_max_right _ _))
    (by exact (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨exit_mono hx hc hB le_rfl hBU, hv, ?_⟩
  intro ν hν n
  obtain ⟨E, hE, hG⟩ := hgreen γ ⟨hγ.1, u₂⟩ P hP n ν
  have hG' := green_mono hG hE.1 (hHB.trans hBU)
  refine ⟨E, amplitude_mono hE hγ.1 hM (hMB.trans hBU), hG', ?_⟩
  intro t ht R hm a s hs hs' h
  have hR : 1 ≤ R := by simpa only [zpow_zero] using hm.1
  have hR' : R < 3 := by simpa only [zero_add, zpow_one] using hm.2
  have ht' : 0 < (t : ℝ) := ht
  have ha : a = Real.sqrt (cstar/γ) * R^γ := by
    exact (div_eq_iff ht'.ne').mpr
      (Sharp.Dyadic.spreading hg hc ht 0 hm (ν := 1) (by simp)).2.1.symm
  have ha0 : 0 < a := div_pos (pow_pos (zero_lt_one.trans_le hR) _) ht'
  obtain ⟨hs0, hl, hh⟩ := time_bounds hγ.1 ht' hR hs hs'
  obtain ⟨hl', hh'⟩ := side_ratio hg hA1 hR hR' hl hh hside h
  obtain ⟨herr, hσ⟩ := hdiff γ hγ.1 u₃ P hP ν hν n R a hR ha hlog hsmall hl' hh'
  have hmin := displacement_lower hg hgc ν.2 hν hA hR ha hs0 hh h
  have hℓ := gaussianLogScale_pos γ
  refine ⟨herr.trans (by gcongr), ?_, gaussian_tail hγ.1 hA1 hdA ha0 hs0 h,
    green_bound hU hC (le_max_right _ _) hE.1 hG' ha0 hs0 h herr hσ⟩
  intro z j ht0 neg x hx' v
  have hf := ht0.trans_lt ENNReal.ofReal_lt_top
  have he := (hv ν (n-1) z).2.2.2.2.2.2 j hf neg _ (((hLive.2 d hd γ hg ν).2 v).1)
  have ht1 := ht0.trans (ENNReal.ofReal_le_ofReal
    ((hu.trans (le_mul_of_one_le_right (sq_nonneg _) (gaussianLogScale_ge_one γ))).trans hmin))
  rw [show n - 2 = n - 1 - 1 by omega] at hx'
  refine (he s hs0 ht1 x hx').trans (ENNReal.ofReal_le_ofReal
    (le_trans (Real.exp_le_exp.mpr ?_) (exp_fourth hγ.1)))
  rw [neg_mul, neg_le_neg_iff, ← inv_mul_le_iff₀ hb, ← mul_assoc, mul_comm b⁻¹]
  exact (mul_le_mul_of_nonneg_right hAb hℓ.le).trans hmin
