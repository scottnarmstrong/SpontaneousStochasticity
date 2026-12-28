module

public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Generators
import SpontaneousStochasticity.Gaussian.Law.Characterization
import SpontaneousStochasticity.Gaussian.Sequence.Law
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Homogenization.Probability.RegCoeffField.Endomorphisms
import Algsuperdiff.Section3.Provider.Corrector.MollifiedDecorrelation

/-!
# Translation and projection onto the first chaos

Stationarity follows from invariance of the Gaussian finite-dimensional laws.
Translation preserves the point and smooth entry generators in both directions,
so the orthogonal projection commutes with the Koopman operators.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Probability.Stationary Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

variable {d : ℕ} {a gamma : ℝ} {psi : Vec d → ℝ}

private theorem map_gaussianChaos_translate (hpsi : IsShellProfile d psi) (a : ℝ) (z : Vec d) :
    Measure.map (translate z) (gaussianZeroShellLaw d a psi).toMeasure =
      (gaussianZeroShellLaw d a psi).toMeasure := by
  classical
  let μ := gaussianZeroShellLaw d a psi
  have hμ : IsGaussianZeroShellLaw d a psi μ := by
    dsimp only [μ]
    rw [gaussianZeroShellLaw_eq_map hpsi a]
    exact isGaussianZeroShellLaw_map_field hpsi a
  let σ := μ.map (translate z)
  have hmap : σ.toMeasure = μ.toMeasure.map (translate z) := rfl
  suffices σ = μ by
    exact hmap.symm.trans (congrArg ProbabilityMeasure.toMeasure this)
  apply isGaussianZeroShellLaw_unique ?_ hμ
  refine ⟨?_, ?_, ?_⟩
  · constructor
    intro I
    let shift : Vec d × Fin d × Fin d → Vec d × Fin d × Fin d :=
      fun p => (p.1 + z, p.2)
    have h := (hμ.gaussian.comp_right shift).hasGaussianLaw I
    have hev : Measurable (fun j : ShellField d => I.restrict (fun p => j p.1 p.2.1 p.2.2)) :=
      Measurable.of_eval fun p => measurable_eval_entry p.1.1 p.1.2.1 p.1.2.2
    refine ⟨hev.aemeasurable, ?_⟩
    rw [hmap, Measure.map_map hev (measurable_translate z)]
    exact h.isGaussian_map
  · intro x i k
    rw [hmap, integral_map (measurable_translate z).aemeasurable
      (measurable_eval_entry x i k).aestronglyMeasurable]
    exact hμ.mean_zero (x + z) i k
  · intro x y i k l m
    have hev : Measurable (fun j : ShellField d => j x i k * j y l m) :=
      (measurable_eval_entry x i k).mul (measurable_eval_entry y l m)
    rw [hmap, integral_map (measurable_translate z).aemeasurable hev.aestronglyMeasurable]
    calc
      _ = ∫ j, j (x + z) i k * j (y + z) l m ∂μ.toMeasure := rfl
      _ = _ := by
        simpa only [add_sub_add_right_eq_sub] using hμ.covariance (x + z) (y + z) i k l m

/-- The canonical Gaussian regularized shell law is invariant under ABK's translation action. -/
theorem gaussianChaos_invariant (hpsi : IsShellProfile d psi) (gamma a : ℝ) :
    VAddInvariantMeasure (Vec d) (RegCoeffField d)
      (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure :=
  zeroShellRegLaw_vaddInvariant _ (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary _ (by
    intro z
    rw [gaussianShellLaw, zeroShellLaw_shellSequenceLawOf]
    exact map_gaussianChaos_translate hpsi a z))

/-- The translated point is the evaluation point shifted by z. -/
theorem koopman_gaussianChaosPoint (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (z x : Vec d) (i k : Fin d) :
    letI := gaussianChaos_invariant hpsi gamma a
    koopman z (gaussianChaosPoint hpsi gamma a x i k) =
      gaussianChaosPoint hpsi gamma a (x + z) i k := by
  let := gaussianChaos_invariant hpsi gamma a
  apply Lp.ext
  have hp := (measurePreserving_const_vadd
    (μ := (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) z).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_compMeasurePreserving (gaussianChaosPoint hpsi gamma a x i k)
      (measurePreserving_const_vadd z), hp.ae (ae_gaussianChaosPoint hpsi gamma a x i k),
      ae_gaussianChaosPoint hpsi gamma a (x + z) i k] with b h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- Substitution in the entry integral translates the probe by −z. -/
theorem koopman_gaussianChaosEntry (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (z : Vec d) (i k : Fin d) {h : Vec d → ℝ} (hp : IsProbeR h)
    (hp' : IsProbeR (fun y => h (y - z))) :
    letI := gaussianChaos_invariant hpsi gamma a
    koopman z (gaussianChaosEntry hpsi gamma a i k hp) =
      gaussianChaosEntry hpsi gamma a i k hp' := by
  let := gaussianChaos_invariant hpsi gamma a
  apply Lp.ext
  have hm := (measurePreserving_const_vadd
    (μ := (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) z).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_compMeasurePreserving (gaussianChaosEntry hpsi gamma a i k hp)
      (measurePreserving_const_vadd z), hm.ae (ae_gaussianChaosEntry hpsi gamma a i k hp),
      ae_gaussianChaosEntry hpsi gamma a i k hp'] with b h1 h2 h3
  exact h1.trans (h2.trans ((entryTestR_translateReg i k h z b).trans h3.symm))

/-- A smooth compactly supported probe stays in the same class under translation. -/
theorem gaussianChaos_probe_sub (z : Vec d) {h : Vec d → ℝ}
    (hc : ContDiff ℝ ∞ h) (hp : IsProbeR h) :
    ContDiff ℝ ∞ (fun y => h (y - z)) ∧ IsProbeR (fun y => h (y - z)) := by
  have hs : ContDiff ℝ ∞ (fun y : Vec d => y - z) := contDiff_id.sub contDiff_const
  refine ⟨hc.comp hs, ?_⟩
  exact hp.comp_homeomorph (Homeomorph.subRight z)

theorem koopman_firstChaos (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (z : Vec d) {f : ScalarL2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure}
    (hf : f ∈ firstChaos hpsi gamma a) :
    letI := gaussianChaos_invariant hpsi gamma a
    koopman z f ∈ firstChaos hpsi gamma a := by
  let := gaussianChaos_invariant hpsi gamma a
  let U := (koopman (μ := (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (E := ℝ) z).toContinuousLinearMap
  have hclosed : IsClosed (⇑U ⁻¹' (firstChaos hpsi gamma a : Set
      (ScalarL2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure))) :=
    (isClosed_firstChaos hpsi gamma a).preimage U.continuous
  refine Submodule.topologicalClosure_minimal _
    (t := (firstChaos hpsi gamma a).comap U.toLinearMap) (Submodule.span_le.2 ?_) hclosed hf
  rintro _ (⟨x, i, k, rfl⟩ | ⟨i, k, h, hc, hp, rfl⟩)
  · change koopman z (gaussianChaosPoint hpsi gamma a x i k) ∈ firstChaos hpsi gamma a
    rw [koopman_gaussianChaosPoint]
    exact gaussianChaosPoint_mem_firstChaos hpsi gamma a _ i k
  · obtain ⟨hc', hp'⟩ := gaussianChaos_probe_sub z hc hp
    change koopman z (gaussianChaosEntry hpsi gamma a i k hp) ∈ firstChaos hpsi gamma a
    rw [koopman_gaussianChaosEntry hpsi gamma a z i k hp hp']
    exact gaussianChaosEntry_mem_firstChaos hpsi gamma a i k hc' hp'

theorem starProjection_firstChaos_koopman_comm (hpsi : IsShellProfile d psi)
    (gamma a : ℝ) (z : Vec d)
    (f : ScalarL2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    letI := gaussianChaos_invariant hpsi gamma a
    (firstChaos hpsi gamma a).starProjection (koopman z f) =
      koopman z ((firstChaos hpsi gamma a).starProjection f) := by
  let := gaussianChaos_invariant hpsi gamma a
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (koopman_firstChaos hpsi gamma a z ((firstChaos hpsi gamma a).starProjection_apply_mem f))
  intro g hg
  rw [← map_sub, Algsuperdiff.Section3.Provider.Corrector.inner_koopman_left]
  exact Submodule.starProjection_inner_eq_zero f _ (koopman_firstChaos hpsi gamma a (-z) hg)

end SpontaneousStochasticity.Gaussian
