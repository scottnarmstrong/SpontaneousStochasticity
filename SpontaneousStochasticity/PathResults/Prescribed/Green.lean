module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
import SpontaneousStochasticity.Localexit.CutoffLimit
import SpontaneousStochasticity.Localexit.RegularCarrier
import SpontaneousStochasticity.Localexit.NewtonLoad
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The norm of the Green difference on a comparison event -/

public section

namespace SpontaneousStochasticity.PathResults.Prescribed

open Homogenization MeasureTheory Set Localexit Viscous
open Algsuperdiff.Section5.Support (cubeSetAt)
open scoped ENNReal

variable {d : ℕ}

private theorem complex_bound {y : Vec d} {ν a K : ℝ} {k : CoeffField d}
    {G : Wave d → Wave d} (hG : greenDifference (openCube y 1) ν a k G)
    (hreal : ∀ b : Vec d → ℝ, MemLp b ∞ (volume.restrict (openCube y 1)) →
      lpNorm b ∞ (volume.restrict (openCube y 1)) ≤ 1 →
      ∀ u v, represents (openCube y 1) ν 0 k b u → represents (openCube y 1) a 0 0 b v →
      ∀ x ∈ openCube y 1, |u x - v x| ≤ K) :
    greenNorm (openCube y 1) G ≤ ENNReal.ofReal (2*K) := by
  let Q := openCube y 1
  let μ := volume.restrict Q
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun h1 => ?_
  obtain ⟨u, v, hu, hv, he⟩ := hG f hf
  have hb (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      MemLp (fun x => L (f x)) ∞ μ ∧ lpNorm (fun x => L (f x)) ∞ μ ≤ 1 := by
    have hm := hf.continuousLinearMap_comp L
    refine ⟨hm, ?_⟩
    rw [← toReal_eLpNorm]
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    rw [ENNReal.ofReal_one]
    exact (eLpNorm_mono hm.aestronglyMeasurable (fun x => (Real.norm_eq_abs _).trans_le (hL (f x)))).trans h1
  obtain ⟨hr, hr'⟩ := hb Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨hi, hi'⟩ := hb Complex.imCLM Complex.abs_im_le_norm
  rw [eLpNorm_exponent_top (by
    rw [he]
    have hcont {b : Wave d} {a : ℝ} {k : CoeffField d} (h : greenValue Q a k f b) :
        Continuous b := by
      have heq : b = fun x => ((b x).re : ℂ) + ((b x).im : ℂ) * Complex.I :=
        funext fun _ => (Complex.re_add_im _).symm
      rw [heq]
      exact (Complex.continuous_ofReal.comp h.1.1).add
        ((Complex.continuous_ofReal.comp h.2.1).mul continuous_const)
    exact ((hcont hu).sub (hcont hv)).aestronglyMeasurable)]
  apply eLpNormEssSup_le_of_ae_bound
  have ho : IsOpen (openCube y 1) := by
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall y zero_lt_one]
    exact Metric.isOpen_ball
  apply ae_restrict_of_forall_mem ho.measurableSet
  intro x hx
  rw [he, two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · exact hreal _ hr hr' _ _ hu.1 hv.1 x hx
  · exact hreal _ hi hi' _ _ hu.2 hv.2 x hx

/-- On every regular sample in the comparison event the Green norm is
bounded by a constant times the tolerance divided by the effective diffusivity. -/
theorem event_green (green : greenOperatorStmt) (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) (reg : ℝ) (hreg : 0 < reg) :
    ∃ g inj C : ℝ, 0 < g ∧ 0 < inj ∧ 0 < C ∧
      ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (hg : 0 < γ ∧ γ ≤ 1/32), γ ≤ g →
      ∀ (ν : Ioi (0 : ℝ)) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1/4) →
      ∀ (j : OmegaReg d γ) (y : Vec d),
        j.1 ∈ localexitComparisonEvent hP ν reg inj y ε →
        let a := (effectiveDiffusivity P hP 0 ν : ℝ)
        ∃ G, greenDifference (openCube y 1) ν a (anchoredStream hg j) G ∧
          greenNorm (openCube y 1) G ≤ ENNReal.ofReal (C * ε / a) := by
  obtain ⟨g, A, hg₀, hA, hcmp⟩ := localexit_fullStreamComparison d cstar hcstar reg hreg
  obtain ⟨N, hN, hlift⟩ := localexit_newtonLift d hd
  refine ⟨g, A⁻¹, 2 * A * N, hg₀, inv_pos.mpr hA, by positivity, ?_⟩
  intro γ P hP hg hγ ν ε hε j y hj a
  have ha : 0 < a := (effectiveDiffusivity P hP 0 ν).2
  obtain ⟨G, hG⟩ := (green d hd y 1 ν a zero_lt_one ν.2 ha (anchoredStream hg j)
    (anchoredStream_continuous hg j).continuousOn (fun x _ => anchoredStream_skew hg j x)).1
  refine ⟨G, hG, ?_⟩
  rw [show 2 * A * N * ε / a = 2 * (A * ε * N / a) by ring]
  apply complex_bound hG
  intro b hb h1 u v hu hv
  obtain ⟨g', hL, hK, hdiv⟩ := hlift y b hb
  have hK' := hK.trans (ENNReal.ofReal_le_ofReal
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hN.le))
  let ω := localexitFullSample hg.1 (hg.2.trans_lt (by norm_num)) j
  have hw : ω.1.1 = j.1 := localexitFullSample_val _ _ j
  have hw' : ω.1.1 ∈ OmegaReg d γ := hw.symm ▸ j.2
  have he : (⟨ω.1.1, hw'⟩ : OmegaReg d γ) = j := Subtype.ext hw
  have h := hcmp hP hg hγ ν ε hε ω hw' y g' N hN.le (hw.symm ▸ hj)
  have heq : cubeSetAt y 0 = openCube y 1 := by
    simpa only [zpow_zero] using Gridholder.gridholder_cubeSetAt_eq_openCube y 0
  rw [heq, he] at h
  obtain ⟨huc, _, U, hU, hsol⟩ := hu
  obtain ⟨hvc, _, V, hV, hsol'⟩ := hv
  refine h hK' hL U V ?_ ?_ u v huc.continuousOn hvc.continuousOn hU.symm hV.symm
  · intro φ
    have hi := hsol.2 φ
    simp only [zero_mul, sub_zero] at hi
    exact hi.trans (hdiv φ)
  · intro φ
    have hi := hsol'.2 φ
    simp only [zero_mul, sub_zero, Pi.zero_apply, add_zero] at hi
    exact hi.trans (hdiv φ)

end SpontaneousStochasticity.PathResults.Prescribed
