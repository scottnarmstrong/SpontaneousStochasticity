module

public import SpontaneousStochasticity.Classical.CampanatoAverages
public import SpontaneousStochasticity.Resolvent.Killed.Iterated
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest

/-! # Bounds for the divergence datum of the killed resolvent -/

public section

namespace SpontaneousStochasticity.Strongrate

open Homogenization MeasureTheory Filter Resolvent
open DivergenceFormProcess.Form ZeroTraceSobolev
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- The maximum principle controls the lifted representative, and its
discounted scalar residual is bounded by twice the load. -/
theorem strongrate_resolvent_residual {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) :
    let Q := openCube z r
    let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
    ∃ u : H10Function Q,
      ofH10Function u = killedResolvent hg j z r nu.property lam.property.le f.1 ∧
      IsScalarForcedWeakSolution (fun x => (nu : ℝ) • (1 : Mat d) + anchoredStream hg j x)
        Q (fun x => f.1 x - (lam : ℝ) * u.toH1Function.toFun x) u.toH1Function ∧
      (∀ᵐ x ∂volume.restrict Q, |u.toH1Function.toFun x| ≤ (lam : ℝ)⁻¹ * A) ∧
      let b := fun x => f.1 x - (lam : ℝ) * u.toH1Function.toFun x
      MemLp b ∞ (volume.restrict Q) ∧ lpNorm b ∞ (volume.restrict Q) ≤ 2 * A := by
  intro Q A
  obtain ⟨u, hclass, hu⟩ :=
    killedResolvent_exists_weak_lift hg j z r nu.property lam.property.le f.1
  have hf : ∀ᵐ x ∂volume.restrict Q, |f.1 x| ≤ A := by
    filter_upwards [ae_le_eLpNormEssSup (f := f.1) (μ := volume.restrict Q)] with x hx
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono f.2.eLpNorm_ne_top
      (by rwa [eLpNorm_exponent_top f.2.aestronglyMeasurable])
  have hub := killedWeak_abs_le (killed_openCube_domain z r)
    nu.property lam.property (Eventually.of_forall (killed_anchoredStream_skew hg j))
    u hu ENNReal.toReal_nonneg hf
  refine ⟨u, hclass, hu, hub, ?_⟩
  let b := fun x => f.1 x - (lam : ℝ) * u.toH1Function.toFun x
  have hb : ∀ᵐ x ∂volume.restrict Q, |b x| ≤ 2 * A := by
    filter_upwards [hf, hub] with x hfx hux
    have hprod : |(lam : ℝ) * u.toH1Function.toFun x| ≤ A := by
      rw [abs_mul, abs_of_nonneg lam.property.le]
      calc
        _ ≤ (lam : ℝ) * ((lam : ℝ)⁻¹ * A) :=
          mul_le_mul_of_nonneg_left hux lam.property.le
        _ = A := by rw [← mul_assoc, mul_inv_cancel₀ lam.property.ne', one_mul]
    exact (abs_sub _ _).trans ((add_le_add hfx hprod).trans_eq (two_mul A).symm)
  have hbn : ∀ᵐ x ∂volume.restrict Q, ‖b x‖ ≤ 2 * A := hb.mono fun x hx => by rwa [Real.norm_eq_abs]
  have hmem : MemLp b ∞ (volume.restrict Q) :=
    memLp_top_of_bound hu.1.aestronglyMeasurable (2 * A) hbn
  refine ⟨hmem, ?_⟩
  have hNorm : eLpNorm b ∞ (volume.restrict Q) ≤ ENNReal.ofReal (2 * A) := by
    rw [eLpNorm_exponent_top hmem.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact hbn.mono fun x hx => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The normalized oscillation used in cutoff regularity is bounded by the
essential supremum of the solution. -/
theorem strongrate_oscillation_le {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hvol : 0 < volume Q) (hfin : volume Q ≠ ⊤)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict Q))
    {A : ℝ} (hA : 0 ≤ A) (hub : ∀ᵐ x ∂volume.restrict Q, |u x| ≤ A) :
    Classical.normalizedCubeOscillation Q u ≤ A := by
  let : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have h := normalizedL2On_sub_volumeAverage_le hQ (ENNReal.toReal_pos hvol.ne' hfin)
    hfin (hu.integrable one_le_two) hu.integrable_sq 0
  rw [Classical.normalizedCubeOscillation]
  simp only [sub_zero] at h
  exact h.trans (normalizedL2On_le_of_ae_abs_le hvol hfin hA hu hub)

end SpontaneousStochasticity.Strongrate
