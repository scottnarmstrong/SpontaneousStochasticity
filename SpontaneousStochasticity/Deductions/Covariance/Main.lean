module

public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Deductions.Covariance.Laws
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Closed.EventSupport
import Mathlib.Topology.Algebra.Order.Field

/-! # Covariance of the weak limit laws -/

public section

namespace SpontaneousStochasticity.Deductions.Covariance

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Set
open Interfaces.Event Scale PathResults
open scoped Topology

private theorem tendsto_viscosity_mul {b : ℝ} (hb : 0 < b) :
    let F := comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))
    Tendsto (fun nu : {v : ℝ // 0 < v} => (⟨b * nu.1, mul_pos hb nu.2⟩ : {v : ℝ // 0 < v})) F F := by
  intro F
  apply tendsto_comap_iff.mpr
  change Tendsto ((fun x : ℝ => b * x) ∘ (Subtype.val : {v : ℝ // 0 < v} → ℝ)) F _
  apply tendsto_comap_iff.mp
  rw [comap_mulLeft_nhdsGT_zero hb]
  exact tendsto_comap

/-- Proposition 8.2(a). The symmetry hull is invariant under every triadic dilation. -/
theorem limitCovarianceAStmt_holds : limitCovarianceAStmt := by
  intro d gamma a occ S D
  dsimp only [omegaStar]
  exact Event.event_symmetryHull_dilate gamma _

/-- Proposition 8.2(b). Dilation passes to the selected laws after rescaling viscosity. -/
theorem limitCovarianceBStmt_holds (hV : viscousLawsStmt) (hscale : killedScalingStmt) :
    limitCovarianceBStmt := by
  intro d hd gamma a hg occ S D star hreg L hL j m x
  have hm : Shell.dilate gamma m j.1 ∈ star := by
    change j.1 ∈ Shell.dilate gamma m ⁻¹' star
    rw [limitCovarianceAStmt_holds gamma a occ S D m]
    exact j.2
  refine ⟨hm, ?_⟩
  let j' : star := ⟨Shell.dilate gamma m j.1, hm⟩
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let y : Vec d := (3 : ℝ) ^ (-m) • x
  let s : ℝ := (3 : ℝ) ^ m
  let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (m : ℝ))
  have hs : s • y = x := by
    dsimp only [s, y]
    rw [smul_smul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num)), one_smul]
  let b : ℝ := (3 : ℝ) ^ (-gamma * (m : ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  let rescale (nu : {v : ℝ // 0 < v}) : {v : ℝ // 0 < v} := ⟨b * nu.1, mul_pos hb nu.2⟩
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hL j x)
    (continuous_affinePullbackPath 0 s t.toNNReal)
  have hscaled := (hL j' y).comp (tendsto_viscosity_mul hb)
  change Tendsto (fun nu => Viscous.livePathLawFor hd hg (Gauge.dilateOmegaReg m sample)
    (rescale nu) y) _ (𝓝 (L j' y)) at hscaled
  have hc (nu : {v : ℝ // 0 < v}) :
      (Viscous.livePathLawFor hd hg sample nu x).map (affinePullbackPath 0 s t.toNNReal) =
        Viscous.livePathLawFor hd hg (Gauge.dilateOmegaReg m sample) (rescale nu) y := by
    have h := viscousPathLaw_dilate hV hscale hd hg sample nu m y
    change (Viscous.livePathLawFor hd hg sample nu (s • y)).map
      (affinePullbackPath 0 s t.toNNReal) = _ at h
    rw [hs] at h
    exact h
  exact tendsto_nhds_unique hpush (hscaled.congr fun nu => (hc nu).symm)

/-- Proposition 8.2(c). Translation passes to the weak limits at the two admissible samples. -/
theorem limitCovarianceCStmt_holds (hV : viscousLawsStmt) (hscale : killedScalingStmt) :
    limitCovarianceCStmt := by
  intro d hd gamma a hg occ S D star hreg L hL j z hz x
  let j' : star := ⟨ShellField.translateSequence z j.1, hz⟩
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hL j (x + z))
    (continuous_affinePullbackPath z 1 1)
  have htranslated := hL j' x
  change Tendsto (fun nu => Viscous.livePathLawFor hd hg (Gauge.translateOmegaReg z sample) nu x)
    _ (𝓝 (L j' x)) at htranslated
  exact tendsto_nhds_unique hpush
    (htranslated.congr fun nu => (viscousPathLaw_translate hV hscale hd hg sample nu z x).symm)

end SpontaneousStochasticity.Deductions.Covariance
