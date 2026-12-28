module

public import SpontaneousStochasticity.Localexit.ComparisonEvent
public import SpontaneousStochasticity.ABKHomogenization.Gauge
import Algsuperdiff.Section5.Provider.CutoffLimitDatum
import Algsuperdiff.Section5.Support.ComparatorComparison

/-! # The finite-cutoff comparison passes to the full anchored coefficient -/

public section

namespace SpontaneousStochasticity.Localexit

open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Field Algsuperdiff.Section5.Provider Algsuperdiff.Section5.Support
open Homogenization MeasureTheory SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

variable {d : ℕ}

private theorem localexit_zeroTrace {U : Set (Vec d)} (u : H10Function U) :
    HasZeroTraceDifferenceOn U u.toH1Function 0 := by
  refine ⟨u, ?_, ?_⟩ <;> intro x <;> simp

private theorem localexit_ae_abs_sub_le {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hm : AEStronglyMeasurable (fun x => f x - g x) (volume.restrict U))
    {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (h : ENNReal.ofReal s * eLpNorm (fun x => f x - g x) ⊤ (volume.restrict U) ≤
      ENNReal.ofReal B) :
    ∀ᵐ x ∂volume.restrict U, |f x - g x| ≤ B / s := by
  rw [eLpNorm_exponent_top hm] at h
  filter_upwards [ae_le_eLpNormEssSup (f := fun x => f x - g x) (μ := volume.restrict U)]
    with x hx
  have hnorm : ENNReal.ofReal |f x - g x| ≤ eLpNormEssSup
      (fun x => f x - g x) (volume.restrict U) := by
    rw [← Real.enorm_eq_ofReal_abs]
    exact hx
  have hmul : ENNReal.ofReal s * ENNReal.ofReal |f x - g x| ≤
      ENNReal.ofReal s * eLpNormEssSup (fun x => f x - g x) (volume.restrict U) :=
    mul_le_mul_of_nonneg_left hnorm zero_le
  have hprod := hmul.trans h
  rw [← ENNReal.ofReal_mul hs.le] at hprod
  exact (le_div_iff₀ hs).mpr
    (by simpa only [mul_comm] using (ENNReal.ofReal_le_ofReal_iff hB).mp hprod)

private theorem localexit_pointwiseComparison {U : Set (Vec d)} (hU : IsOpen U)
    {u v uRep vRep : Vec d → ℝ} (hu : ContinuousOn uRep U) (hv : ContinuousOn vRep U)
    (hUrep : uRep =ᵐ[volume.restrict U] u) (hVrep : vRep =ᵐ[volume.restrict U] v)
    {B : ℝ} (h : ∀ᵐ x ∂volume.restrict U, |u x - v x| ≤ B) :
    ∀ x ∈ U, |uRep x - vRep x| ≤ B := by
  apply le_of_ae_le_of_continuousOn hU _ ((hu.sub hv).abs) continuousOn_const
  filter_upwards [h, hUrep, hVrep] with x hx hxU hxV
  simpa only [Pi.sub_apply, hxU, hxV] using hx

/-- On the comparison event, the same error bound holds for continuous
representatives of the anchored and constant-coefficient Dirichlet solutions. -/
theorem localexit_fullStreamComparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ gamma₀ C : ℝ, 0 < gamma₀ ∧ 0 < C ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P),
        ∀ (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma₀ →
        ∀ (nu : {v : ℝ // 0 < v}) (eps : ℝ), eps ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        ∀ (omega : FullSample d gamma) (hreg : omega.1.1 ∈ OmegaReg d gamma)
          (y : Vec d) (g : Vec d → Vec d) (K : ℝ), 0 ≤ K →
          omega.1.1 ∈ localexitComparisonEvent hP nu Creg C⁻¹ y eps →
          holderSeminormOn (cubeSetAt y 0) (1 / 2) g ≤ ENNReal.ofReal K →
          MemVectorL2 (cubeSetAt y 0) g →
          ∀ (u v : H10Function (cubeSetAt y 0)),
            IsDivFormWeakSolutionOn
              (fun x => nu.1 • (1 : Mat d) + anchoredStream hg ⟨omega.1.1, hreg⟩ x)
              (cubeSetAt y 0) u.toH1Function g →
            IsDivFormWeakSolutionOn
              (fun _ => (effectiveDiffusivity P hP 0 nu : ℝ) • (1 : Mat d))
              (cubeSetAt y 0) v.toH1Function g →
            ∀ (uRep vRep : Vec d → ℝ),
              ContinuousOn uRep (cubeSetAt y 0) → ContinuousOn vRep (cubeSetAt y 0) →
              uRep =ᵐ[volume.restrict (cubeSetAt y 0)] u.toH1Function.toFun →
              vRep =ᵐ[volume.restrict (cubeSetAt y 0)] v.toH1Function.toFun →
              ∀ x ∈ cubeSetAt y 0,
                |uRep x - vRep x| ≤ C * eps * K / (effectiveDiffusivity P hP 0 nu : ℝ) := by
  obtain ⟨gamma₀, C, hgamma₀, hC, hfinite⟩ :=
    localexit_finiteCutoffComparison d cstar hcstar Creg hCreg
  refine ⟨gamma₀, C, hgamma₀, hC, ?_⟩
  intro gamma P hP hg hgamma nu eps hep omega hreg y g K hK hevent hhol hgL
    u v hu hv uRep vRep huRep hvRep huEq hvEq
  let M := cutoffABKModel P hP nu
  let s := (effectiveDiffusivity P hP 0 nu : ℝ)
  have hs : 0 < s := (effectiveDiffusivity P hP 0 nu).2
  have hCe : 0 ≤ C * eps := mul_nonneg hC.le hep.1.le
  have hB : 0 ≤ C * eps * K := mul_nonneg hCe hK
  apply localexit_pointwiseComparison (isOpen_cubeSetAt y 0) huRep hvRep huEq hvEq
  have hu' := (ABKHomogenization.anchoredStream_weakSolution_iff_abk hg omega hreg
    nu.1 u.toH1Function g).mp hu
  refine ae_abs_sub_le_of_cutoff_bounds M omega y 0 0 hgL v.toH1Function.memL2
    (m₀ := 0) ?_ (localexit_zeroTrace u) hu'
  intro m hm um hum humw
  obtain ⟨wm, hwmf, hwmg⟩ := hum
  have hf := hfinite hP hgamma nu eps hep y g omega.1 hevent m hm um v.toH1Function
    ⟨⟨wm, fun x => by simpa using hwmf x, fun x => by simpa using hwmg x⟩, humw⟩
    ⟨⟨v, fun _ => rfl, fun _ => rfl⟩, hv⟩
  apply localexit_ae_abs_sub_le (um.memL2.aestronglyMeasurable.sub
    v.toH1Function.memL2.aestronglyMeasurable) hs hB
  refine hf.trans ?_
  rw [ENNReal.ofReal_mul hCe]
  exact mul_le_mul_of_nonneg_left hhol zero_le

end SpontaneousStochasticity.Localexit
