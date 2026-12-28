module

public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowBuffer
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SepBall
public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Cellprob.CellEvent
import Mathlib.Analysis.SpecificLimits.Normed
import SpontaneousStochasticity.Domain.ViscousCurrent
import SpontaneousStochasticity.Domain.ViscousEnergy
import SpontaneousStochasticity.Cellpair.GradientMean
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import Homogenization.Besov.Poincare.Projection
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit
import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Cellpair.FractionalVectorProjection
import SpontaneousStochasticity.Cellpair.SchwartzParts
import SpontaneousStochasticity.Fractional.FrozenDuality
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Domain.CutoffDerivative
import SpontaneousStochasticity.Domain.WeakGradientLimit
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Endpoint.FrozenMultiplier
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.DomainTheorem.Subcritical
import SpontaneousStochasticity.Domain.Close.SmoothMultiplier
import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Buffered window regularity and bounds for tests of the current -/

public section

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory Set
  TemperedDistribution TopologicalSpace
open Interfaces.Closed Interfaces.Oplimit
open scoped Distributions ENNReal

theorem local_sobolev_weaken {d : ℕ} {q A B : ℝ} {f : Vec d → ℝ}
    (hf : HasSobolevNormLE q f A) (hAB : A ≤ B) : HasSobolevNormLE q f B := by
  obtain ⟨u, U, hu, hU, hA⟩ := hf
  exact ⟨u, U, hu, hU, hA.trans hAB⟩

theorem local_sobolev_lower {d : ℕ} {q s B : ℝ} {f : Vec d → ℝ}
    (hqs : q ≤ s) (hf : HasSobolevNormLE s f B) : HasSobolevNormLE q f B := by
  obtain ⟨u, U, hu, hU, hB⟩ := hf
  obtain ⟨v, hv, hnorm⟩ := Domain.domain_lower_bessel_gradient hqs hU
  exact ⟨u, v, hu, hv, hnorm.trans hB⟩

theorem local_sobolev_sub {d : ℕ} {q A B : ℝ} {f g : Vec d → ℝ}
    (hf : HasSobolevNormLE q f A) (hg : HasSobolevNormLE q g B) :
    HasSobolevNormLE q (fun x => f x - g x) (A + B) := by
  obtain ⟨u, U, hu, hU, hA⟩ := hf
  obtain ⟨v, V, hv, hV, hB⟩ := hg
  refine ⟨u - v, U - V, ?_, ?_, (norm_sub_le _ _).trans (add_le_add hA hB)⟩
  · filter_upwards [Lp.coeFn_sub u v, hu, hv] with x h hx hy
    rw [h, Pi.sub_apply, hx, hy, Complex.ofReal_sub]
  · change besselPotential _ ℂ q (Lp.toTemperedDistributionCLM ℂ volume 2 (u - v)) =
      Lp.toTemperedDistributionCLM ℂ volume 2 (U - V)
    change besselPotential _ ℂ q (Lp.toTemperedDistributionCLM ℂ volume 2 u) =
      Lp.toTemperedDistributionCLM ℂ volume 2 U at hU
    change besselPotential _ ℂ q (Lp.toTemperedDistributionCLM ℂ volume 2 v) =
      Lp.toTemperedDistributionCLM ℂ volume 2 V at hV
    rw [map_sub, map_sub, hU, hV, map_sub]

theorem local_sobolev_zero {d : ℕ} {q B : ℝ} (hB : 0 ≤ B) :
    HasSobolevNormLE q (fun _ : Vec d => 0) B := by
  refine ⟨0, 0, ?_, ?_, by simpa only [norm_zero] using hB⟩
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EVec d))] with x hx
    simpa only [Complex.ofReal_zero, Pi.zero_apply] using hx
  · simp only [← Lp.toTemperedDistributionCLM_apply, map_zero]

theorem local_smooth_multiplier {d : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (b : Vec d → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Vec d → ℝ) (B : ℝ), HasSobolevNormLE q f B →
      HasSobolevNormLE q (fun x => b x * f x) (M * B) := by
  let e : EVec d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  obtain ⟨T, hT⟩ := Domain.domain_smooth_bessel_multiplier hq hq' (b ∘ e)
    (hb.comp e.contDiff) (hbc.comp_homeomorph e.toHomeomorph)
  refine ⟨‖T‖, norm_nonneg _, fun f B hf => ?_⟩
  obtain ⟨u, v, hu, hv, hB⟩ := hf
  obtain ⟨w, hw, hW⟩ := hT u v hv
  refine ⟨w, T v, ?_, hW, (T.le_opNorm v).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))⟩
  filter_upwards [hu, hw] with x hx hy
  rw [hy, hx, Complex.real_smul, ← Complex.ofReal_mul]
  rfl

/-- The windowed generator pairing is bounded by the positive Sobolev norm. -/
theorem local_source_bound {d : ℕ} {G : Opens (Vec d)} (chi : 𝓓(G, ℝ))
    (v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Vec d → ℝ) (B : ℝ), HasSobolevNormLE q f B →
      IntegrableOn (fun x => chi x * f x * v x) (G : Set (Vec d)) ∧
      |∫ x in (G : Set (Vec d)), chi x * f x * v x| ≤ C * B := by
  let μ := volume.restrict (G : Set (Vec d))
  let g (x : Vec d) := chi x * v x
  obtain ⟨M, hM⟩ := chi.hasCompactSupport.exists_bound_of_continuous chi.continuous
  have hchi : MemLp (⇑chi) ∞ μ := memLp_top_of_bound chi.continuous.aestronglyMeasurable M
    (.of_forall hM)
  have hg : MemLp g 2 μ := hchi.mul (Lp.memLp v)
  let e : EVec d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let gm := hg.toLp g
  refine ⟨‖gm‖, norm_nonneg _, fun f B hf => ?_⟩
  obtain ⟨u, w, hu, hw, hB⟩ := local_sobolev_lower hq hf
  have uw : u = w := by
    apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EVec d)) 2).toLinearMap)
    rw [besselPotential_zero, ContinuousLinearMap.id_apply] at hw
    exact hw
  have hnorm : ‖u‖ ≤ B := uw ▸ hB
  have hreal : MemLp (f ∘ e) 2 volume :=
    MemLp.ae_eq (hu.mono fun x hx => by
      change Complex.re (u x) = f (e x)
      rw [hx, Complex.ofReal_re]; rfl) (Complex.reCLM.comp_memLp u)
  have hrealNorm : eLpNorm (f ∘ e) 2 volume = eLpNorm (⇑u) 2 volume := by
    apply eLpNorm_congr_norm_ae hreal.aestronglyMeasurable (Lp.aestronglyMeasurable u)
    filter_upwards [hu] with x hx
    change ‖f (e x)‖ = ‖u x‖
    rw [hx, Complex.norm_real]
    rfl
  have he := PiLp.volume_preserving_ofLp (ι := Fin d)
  have hfw : MemLp f 2 volume := he.map_eq ▸ e.toHomeomorph.measurableEmbedding.memLp_map_measure_iff.mpr hreal
  have hfr : MemLp f 2 μ := hfw.restrict _
  let fm := hfr.toLp f
  have hfNorm : ‖fm‖ ≤ B := by
    rw [Lp.norm_toLp]
    calc
      _ ≤ (eLpNorm f 2 volume).toReal := ENNReal.toReal_mono hfw.eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ = ‖u‖ := by
        rw [← eLpNorm_comp_measurePreserving hfw.aestronglyMeasurable he]
        change (eLpNorm (f ∘ e) 2 volume).toReal = ‖u‖
        rw [hrealNorm, Lp.norm_def]
      _ ≤ B := hnorm
  have hfg : IntegrableOn (fun x => chi x * f x * v x) (G : Set (Vec d)) := by
    change Integrable _ μ
    refine (hfr.integrable_mul hg).congr (.of_forall fun x => ?_)
    change f x * (chi x * v x) = chi x * f x * v x
    ring
  refine ⟨hfg, ?_⟩
  have heq : inner ℝ gm fm = ∫ x in (G : Set (Vec d)), chi x * f x * v x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hfr.coeFn_toLp] with x hx hy
    change inner ℝ (gm x) (fm x) = _
    rw [show gm x = g x from hx, show fm x = f x from hy, Real.inner_apply]
    dsimp only [g]
    ring
  rw [← heq, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm gm fm).trans (mul_le_mul_of_nonneg_left hfNorm (norm_nonneg _))

end SpontaneousStochasticity.Yaglom
