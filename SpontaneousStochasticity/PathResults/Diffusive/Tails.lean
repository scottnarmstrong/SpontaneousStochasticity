module

public import SpontaneousStochasticity.PathResults.Diffusive.Constants
import SpontaneousStochasticity.PathResults.Diffusive.Geometry
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Sharp.Heat.Tails
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Exit and Gaussian bounds on the two inner cubes -/

public section

namespace SpontaneousStochasticity.PathResults.Diffusive

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

variable {A B a b : ℝ} {n : ℤ}

private theorem exp_fourth (hγ : 0 < γ) :
    Real.exp (-(4 * gaussianLogScale γ)) ≤ γ^4 := by
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  unfold gaussianLogScale
  norm_num
  linarith only [neg_le_abs (Real.log γ)]

private theorem gaussian_exponent (hγ : 0 < γ)
    (hA : 32 * (2 * (d : ℝ) + 4) ≤ A^2) {r σ : ℝ} (hσ : 0 < σ)
    (hr : A^2 * gaussianLogScale γ * σ ≤ 2 * r^2) :
    (2 * d : ℝ) * Real.exp (-((r/2)^2 / (4*σ))) ≤ γ^4 := by
  have hℓ := gaussianLogScale_ge_one γ
  have hh : (2 * (d : ℝ) + 4) * gaussianLogScale γ ≤ (r/2)^2 / (4*σ) := by
    rw [le_div_iff₀ (by positivity)]
    have := gaussianLogScale_pos γ
    have hl := mul_le_mul_of_nonneg_right hA
      (show 0 ≤ gaussianLogScale γ * σ by positivity)
    linarith only [hl, hr]
  have hd : 2 * (d : ℝ) ≤ 2 * d * gaussianLogScale γ :=
    le_mul_of_one_le_right (by positivity) hℓ
  calc
    _ ≤ Real.exp (2*d*gaussianLogScale γ) * Real.exp (-((r/2)^2 / (4*σ))) :=
      mul_le_mul_of_nonneg_right (hd.trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _))) (Real.exp_pos _).le
    _ ≤ Real.exp (-(4 * gaussianLogScale γ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hh]
    _ ≤ _ := exp_fourth hγ

/-- Lemma 9.3 (iii). The same side works throughout the allowed range
of Gaussian times. -/
theorem gaussian_tail (hγ : 0 < γ) (hA : 1 ≤ A)
    (hd : 32 * (2 * (d : ℝ) + 4) ≤ A^2) (ha : 0 < a) {s : ℝ} (hs : 0 < s)
    (h : diffusiveSide γ A a s n) (σ : ℝ≥0) (hσ : 0 < σ) (hσ' : (σ : ℝ) ≤ 2*a*s) :
    Sharp.Spectrum.heatLaw d σ (openCube 0 ((3 : ℝ)^(n-2)))ᶜ ≤ ENNReal.ofReal (γ^4) := by
  let r := (3 : ℝ)^(n-2)
  have hr : 0 < r := by unfold r; positivity
  have hσr : 0 < (σ : ℝ) := hσ
  have hℓ := gaussianLogScale_pos γ
  have hl : A^2 * gaussianLogScale γ * (σ : ℝ) ≤ 2 * r^2 := by
    have hm := mul_le_mul_of_nonneg_left hσ' (show 0 ≤ A^2 * gaussianLogScale γ by positivity)
    unfold r
    linarith only [hm, side_lower hA ha hs h]
  have he := gaussian_exponent hγ hd hσr hl
  have hm := Sharp.Heat.heat_increment_tail (d := d) σ (r/2) hσr (by positivity)
  rw [Real.toNNReal_coe] at hm
  have hc : (openCube (0 : Vec d) r)ᶜ = {y | r/2 ≤ ‖y‖} := by
    rw [Classical.openCube_eq_supBall 0 hr]
    ext y
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, mem_ofPred_eq]
  change Sharp.Spectrum.heatLaw d σ (openCube 0 r)ᶜ ≤ _
  rw [hc]
  refine hm.trans ?_
  have hle := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (by positivity)] at hle
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast] using hle

/-- Lemma 9.3 (ii). The threshold alone ensures the pointwise estimate
for the two viscous families at every inner start. -/
theorem exit_tail {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
    {hP : ShellLaw d γ cstar P} {p : ExitParameters}
    (h : exitEstimates hd hg hP p b B) (hB : 0 < B)
    (hu : onset p ≤ A^2) (hA : 4 * B ≤ A^2)
    {ν : Ioi (0 : ℝ)} {s : ℝ≥0} (hs : 0 < s)
    (hl : A^2 * gaussianLogScale γ ≤ displacementMinScale ν cstar γ s (n-1))
    (z : Vec d) (j : OmegaReg d γ)
    (ht : threshold hP p ν (n-1) z j.1 ≤ ENNReal.ofReal (onset p))
    (neg : Bool) (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ)^(n-2))) :
    let v := if neg then Gauge.negateOmegaReg j else j
    (livePathLawFor hd hg v ν x).toMeasure
      {w | ContinuousPath.exitTime (openCube z ((3 : ℝ)^(n-1))) w ≤ (s : ℝ≥0∞)} ≤
      ENNReal.ofReal (γ^4) := by
  intro v
  let : NeZero d := ⟨by omega⟩
  let Y := exitDepth hP p ν (n-1) z j.1
  have hfin : Y ≠ ⊤ := by
    intro hy
    change Threshold.exitThreshold p.delta γ Y ≤ _ at ht
    simp only [Threshold.exitThreshold, hy, ite_true, top_le_iff] at ht
    exact ENNReal.ofReal_ne_top ht
  obtain ⟨K, hK⟩ := Threshold.viscous_admissible_exit_family hd hg j ν neg
    (livePathLawFor hd hg v ν) (livePathLawFor_isViscousPathFamily hd hg v ν)
  have he := ((h ν (n-1)).2.2.2.2 z j Y.toNat (ENat.natCast_toNat hfin).symm
    neg _ K hK).2 s hs
  have ht' := ht.trans (ENNReal.ofReal_le_ofReal
    ((hu.trans (le_mul_of_one_le_right (sq_nonneg _) (gaussianLogScale_ge_one γ))).trans hl))
  rw [show n - 2 = n - 1 - 1 by omega] at hx
  refine (he ht' x hx).trans (ENNReal.ofReal_le_ofReal
    (le_trans (Real.exp_le_exp.mpr ?_) (exp_fourth hg.1)))
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hB, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hA (gaussianLogScale_pos γ).le).trans hl

end

end SpontaneousStochasticity.PathResults.Diffusive
