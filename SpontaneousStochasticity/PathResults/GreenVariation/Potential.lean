module

public import SpontaneousStochasticity.PathResults.GreenVariation.Boundary
public import SpontaneousStochasticity.Sharp.Elliptic.Regularity
import SpontaneousStochasticity.Sharp.Elliptic.WaveBounds
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Brown.Forcing

/-! # Half-Hölder control of the potential with a bounded Laplacian load -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Viscous Sharp Sharp.Elliptic
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

open Holdercut

/-- A uniformly bounded potential with bounded right-hand side has a
half-Hölder bound on the same regularity event, uniformly over the loads. -/
theorem potential_holder (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) (m : ℤ)
      (ν : Ioi (0 : ℝ)) (s D R : ℝ), 0 < s → 0 < D → 0 ≤ R → D / s ≤ 2 →
      regularityAt hg j m ν s R →
      let l := (3 : ℝ) ^ m
      let Q := openCube (0 : Vec d) l
      1 ≤ l → ∀ (f p : Vec d → ℝ), Test Q f → Continuous p →
      (∀ x ∈ Q, |p x| ≤ 2 * D⁻¹) →
      ∀ u : H10Function Q, u.toH1Function.toFun =ᵐ[volume.restrict Q] p →
      IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x)
        Q (euclideanCoordLaplacian f) u.toH1Function →
      ∀ x ∈ Q, ∀ y ∈ Q, |p x - p y| ≤ C * R * D⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) *
        Real.sqrt (vecNorm (x - y)) := by
  obtain ⟨Cn, hCn, hn⟩ := Brown.brownian_newton_divergence d hd
  let C := 4 + 2 * Cn
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro γ hg j m ν s D R hs hD hR hratio hr l Q hl f p hf hp hpB u hup hu
  let M := D⁻¹
  have hM : 0 < M := inv_pos.mpr hD
  have hl₀ : 0 < l := by linarith
  let F := euclideanCoordLaplacian f
  have hFc : Continuous F := (contDiff_euclideanCoordLaplacian hf.smooth).continuous
  have hF : ∀ᵐ x ∂volume.restrict Q, ‖F x‖ ≤ D * M := by
    filter_upwards [ae_restrict_mem (viscousCube_domain (0 : Vec d) l).isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, show D * M = 1 from mul_inv_cancel₀ hD.ne']
    exact hf.laplace x hx
  have hFm : MemLp F ∞ (volume.restrict Q) :=
    memLp_top_of_bound hFc.aestronglyMeasurable _ hF
  have hFn : lpNorm F ∞ (volume.restrict Q) ≤ D * M := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hFm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound hF)
  obtain ⟨g, K, hK, hsize, hHolder, hdiv⟩ := hn 0 m F hFm
  have hweak : IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x)
      Q u.toH1Function g := isDivFormWeakSolutionOn_def.2 fun φ => (hu.2 φ).trans (by rw [hdiv φ, neg_neg])
  have hsemi := holdercut_le_of_bound hK hHolder
  have hfin := hsemi.trans_lt ENNReal.ofReal_lt_top
  have hK' := ENNReal.toReal_le_of_le_ofReal hK hsemi
  have haeb : ∀ᵐ x ∂volume.restrict Q, |u.toH1Function.toFun x| ≤ 2 * M := by
    filter_upwards [hup, ae_restrict_mem (viscousCube_domain (0 : Vec d) l).isOpen.measurableSet] with x hx hxQ
    rw [hx]
    exact hpB x hxQ
  have hosc := oscillation_le_of_ae_bound 0 hl₀ (by positivity : 0 ≤ 2 * M) haeb
  have hsize' : (3 : ℝ) ^ ((m : ℝ) / 2) * K ≤ Cn * l * (D * M) :=
    hsize.trans (mul_le_mul_of_nonneg_left hFn (by positivity))
  have hscale : (3 : ℝ) ^ (3 * (m : ℝ) / 2) = l * (3 : ℝ) ^ ((m : ℝ) / 2) := by
    dsimp [l]
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have hdatum : holdercutEstimateDatum m 0 s u.toH1Function.toFun g ≤ C * M * l ^ 2 := by
    unfold holdercutEstimateDatum
    rw [hscale]
    have hload : s⁻¹ * (l * (3 : ℝ) ^ ((m : ℝ) / 2)) * (holdercutDataSeminorm Q g).toReal ≤
        2 * Cn * M * l ^ 2 := calc
      _ ≤ s⁻¹ * (l * (3 : ℝ) ^ ((m : ℝ) / 2)) * K := by gcongr
      _ = s⁻¹ * l * ((3 : ℝ) ^ ((m : ℝ) / 2) * K) := by ring
      _ ≤ s⁻¹ * l * (Cn * l * (D * M)) := by gcongr
      _ = Cn * M * l ^ 2 * (D / s) := by ring
      _ ≤ 2 * Cn * M * l ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hratio (show 0 ≤ Cn * M * l ^ 2 by positivity)]
    have hosc' : 2 * (2 * M) ≤ 4 * M * l ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ l ^ 2 by nlinarith) (show 0 ≤ 4 * M by positivity)
      linarith
    have hsum := add_le_add (hosc.trans hosc') hload
    refine hsum.trans ?_
    dsimp [C]
    exact le_of_eq (by ring)
  intro x hx y hy
  have hh := hr g hfin u hweak p hp.continuousOn hup.symm x hx y hy
  rw [euclideanDist_eq_vecNorm] at hh
  have hpow : l ^ 2 / Real.sqrt l = (3 : ℝ) ^ (3 * (m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast l 2, ← Real.rpow_sub hl₀]
    dsimp [l]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  calc
    _ ≤ R * (C * M * l ^ 2) * Real.sqrt (vecNorm (x - y)) / Real.sqrt l := by
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hl₀)).mpr
      simpa only [mul_comm (|p x - p y|)] using hh.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdatum hR) (Real.sqrt_nonneg _))
    _ = _ := by rw [← hpow]; ring

end SpontaneousStochasticity.PathResults.GreenVariation
