module

public import SpontaneousStochasticity.ABKHomogenization.ActiveScale
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import SpontaneousStochasticity.ABKHomogenization.Comparison
import SpontaneousStochasticity.ABKHomogenization.Covariance
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.ABKHomogenization.Size

/-! # Homogenization at every scale

The same scalar enters the scaling identity, relative approximation and
all-load Dirichlet comparison. All their constants are chosen before the
viscosity, scale and shell law.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support MeasureTheory
open scoped ENNReal

/-- The scaling identity and all bounds of the scaling-and-size lemma. -/
theorem effectiveDiffusivity_scaling_and_size (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
            let D : {v : ℝ // 0 < v} := ⟨Real.sqrt (cstar / gamma),
              Real.sqrt_pos.2 (div_pos hcstar hgamma)⟩
            let sigma := (effectiveDiffusivity P hP m nu : ℝ)
            let profile := Real.sqrt (nu.1 ^ 2 + cstar * gamma⁻¹ *
              (3 : ℝ) ^ (2 * gamma * (m : ℝ)))
            let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (m : ℝ)) * nu.1,
              mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.2⟩
            (sigma = (3 : ℝ) ^ (gamma * (m : ℝ)) * (effectiveDiffusivity P hP 0 nu' : ℝ)) ∧
            (1 / 2 ≤ sigma / profile ∧ sigma / profile ≤ 2) ∧
              (∀ j : ℤ, j ≤ m →
                1 / 2 ≤ sigma / (effectiveDiffusivity P hP j nu : ℝ) ∧
                  sigma / (effectiveDiffusivity P hP j nu : ℝ) ≤
                    2 * (3 : ℝ) ^ (gamma * ((m - j : ℤ) : ℝ))) ∧
              (1 / 2) * D.1 * (3 : ℝ) ^ (gamma * (m : ℝ)) ≤ sigma ∧
              (activeScale D ⟨gamma, hgamma⟩ nu ≤ m →
                sigma ≤ 2 * D.1 * (3 : ℝ) ^ (gamma * (m : ℝ))) := by
  obtain ⟨gamma0, hgamma0, hgamma032, hsize⟩ := effectiveDiffusivity_size d cstar hcstar
  refine ⟨gamma0, hgamma0, hgamma032, ?_⟩
  intro gamma hgamma hsmall P hP m nu
  exact ⟨effectiveDiffusivity_scaling P hP m nu, hsize gamma hgamma hsmall P hP m nu⟩

/-- Homogenization at every scale (Proposition 2.1), with the moment and
comparison clauses using the same measurable amplitude. -/
theorem homogenization_at_every_scale (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
            let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
            let sigma := (effectiveDiffusivity P hP m nu : ℝ)
            let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (m : ℝ)) * nu.1,
              mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.2⟩
            (sigma = (3 : ℝ) ^ (gamma * (m : ℝ)) * (effectiveDiffusivity P hP 0 nu' : ℝ)) ∧
            (|sigma - Real.sqrt (nu.1 ^ 2 + cstar * gamma⁻¹ *
                (3 : ℝ) ^ (2 * gamma * (m : ℝ)))| ≤
              C * Real.sqrt gamma * |Real.log gamma| * sigma) ∧
            ∃ E : ShellSequence d → ℝ, (∀ j, 0 ≤ E j) ∧ Measurable E ∧
              (∀ p : ℝ, 1 ≤ p → p ≤ C⁻¹ * gamma⁻¹ * |Real.log gamma|⁻¹ →
                (∫⁻ j, ENNReal.ofReal (E j) ^ p ∂P.toMeasure) ^ p⁻¹ ≤
                  ENNReal.ofReal (C * (Real.sqrt p + Real.sqrt |Real.log gamma|) *
                    Real.sqrt gamma * |Real.log gamma| ^ 3)) ∧
              ∀ᵐ j ∂P.toMeasure, ∃ hreg : j ∈ OmegaReg d gamma,
                ∀ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K →
                  (∀ x ∈ U, ∀ y ∈ U, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) →
                  ∀ (u v : H10Function U),
                    IsDivFormWeakSolutionOn
                      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg ⟨j, hreg⟩ x)
                      U u.toH1Function g →
                    IsDivFormWeakSolutionOn (fun _ => sigma • (1 : Mat d)) U v.toH1Function g →
                    ENNReal.ofReal ((3 : ℝ) ^ (-(m : ℝ))) *
                        eLpNorm (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x)
                          ⊤ (volume.restrict U) ≤
                      ENNReal.ofReal (E j * sigma⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * K) := by
  obtain ⟨gB, CB, hgB, hgB32, hCB, hB⟩ := anchored_homogenization_comparison d cstar hcstar
  obtain ⟨gR, CR, hgR, _, hCR, hR⟩ := effectiveDiffusivity_relative d cstar hcstar
  let C := max CB CR
  have hC : 0 < C := hCB.trans_le (le_max_left _ _)
  refine ⟨min gB gR, C, lt_min hgB hgR, (min_le_left _ _).trans hgB32, hC, ?_⟩
  intro gamma hg hgam P hP m nu
  refine ⟨effectiveDiffusivity_scaling P hP m nu, ?_, ?_⟩
  · have h := (hR gamma hg.1 (hgam.trans (min_le_right _ _)) P hP).2 m nu
    refine h.trans ?_
    have h1 := mul_le_mul_of_nonneg_right (le_max_right CB CR) (Real.sqrt_nonneg gamma)
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Real.log gamma))
    exact mul_le_mul_of_nonneg_right h2 (effectiveDiffusivity P hP m nu).2.le
  · obtain ⟨E, hE0, hEm, hEmom, hEae⟩ := hB gamma hg
      (hgam.trans (min_le_left _ _)) P hP m nu
    refine ⟨E, hE0, hEm, ?_, hEae⟩
    intro p hp hpr
    have hpr' : p ≤ CB⁻¹ * gamma⁻¹ * |Real.log gamma|⁻¹ :=
      hpr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (inv_anti₀ hCB (le_max_left CB CR))
          (inv_nonneg.mpr hg.1.le)) (inv_nonneg.mpr (abs_nonneg _)))
    refine (hEmom p hp hpr').trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left CB CR)
      (add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg |Real.log gamma|))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg gamma)
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg _) 3)

end SpontaneousStochasticity.ABKHomogenization
