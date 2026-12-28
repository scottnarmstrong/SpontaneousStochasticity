module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
import SpontaneousStochasticity.BlockExpansion.FluxTest.Approximation
import SpontaneousStochasticity.BlockExpansion.FluxTest.Averages
import SpontaneousStochasticity.BlockExpansion.FluxTest.Estimate
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint
import SpontaneousStochasticity.BlockExpansion.FluxTest.Sobolev
import SpontaneousStochasticity.BlockExpansion.FluxTest.Testing
import SpontaneousStochasticity.BlockExpansion.FluxTest.Truncation

/-! # Mean-square sublinearity and testing stationary fluxes

We first center the primitives and approximate their gradients by gradients
of bounded observables. For the finite family, we test on each realization
and truncate the entire sum. Two thresholds allow us to pass to the mean
directly using the second moments from part (i).
-/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q" => openCube (0 : Vec d) 1
local notation "ν₀" => volumeMeasureOn (openCube (0 : Vec d) 1)
local instance : IsProbabilityMeasure ν₀ := unit_prob

private theorem real_moments {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {b : ℝ → Ω → ℝ≥0∞}
    (hb : ∀ R, 0 < R → AEMeasurable (b R) m ∧ (∫⁻ ω, b R ω ^ 2 ∂m) < ∞)
    (ht : Tendsto (fun R => ∫⁻ ω, b R ω ^ 2 ∂m) atTop (𝓝 0)) :
    (∀ R, 0 < R → (∀ᵐ ω ∂m, b R ω < ∞) ∧ Integrable (fun ω => (b R ω).toReal ^ 2) m) ∧
    Tendsto (fun R => ∫ ω, (b R ω).toReal ^ 2 ∂m) atTop (𝓝 0) := by
  have hm (R) (hR : 0 < R) : AEMeasurable (fun ω => b R ω ^ 2) m :=
    (hb R hR).1.pow_const (2 : ℕ)
  have he (R) (hR : 0 < R) := ae_lt_top' (hm R hR) (hb R hR).2.ne
  constructor
  · intro R hR
    constructor
    · filter_upwards [he R hR] with ω hw
      by_contra! h
      rw [top_le_iff.mp h] at hw
      simp at hw
    · simpa only [ENNReal.toReal_pow] using
        integrable_toReal_of_lintegral_ne_top (hm R hR) (hb R hR).2.ne
  · have hl := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    rw [ENNReal.toReal_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simpa only [Function.comp_apply, ENNReal.toReal_pow] using (integral_toReal (hm R hR) (he R hR)).symm

variable {N : ℕ}

/-- Only the spatial integral is split into individual pairings. -/
private theorem family_bound {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Q)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ x, euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤ C)
    {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    {F : Fin N → ShellGradientL2 P} {q : Fin N → ShellSequence d → HilbertVec d}
    (hq : ∀ i, SolenoidalRealization P (q i))
    {u : Fin N → ShellSequence d → Vec d → ℝ} (hu : ∀ i, IsPotential (F i) (u i))
    {R : ℝ} (hR : 0 < R)
    (hb : ∀ i, ∀ᵐ ω ∂P.toMeasure, centeredSize p R (u i ω) < ∞) :
    ∀ᵐ ω ∂P.toMeasure,
      |avg χ R (fun t => ∑ i, ⟪q i t, F i t⟫_ℝ) ω| ≤
        ∑ i, fluxFactor C p (q i) R ω * (centeredSize p R (u i ω)).toReal := by
  have hall := ae_all_iff.2 fun i => ae_tested hχ hc hs hC hD hp hp' (hq i) (hu i) hR (hb i)
  filter_upwards [hall] with ω hw
  let a (i : Fin N) (x : Vec d) := χ x * ⟪q i (shiftR R (ω,x)), F i (shiftR R (ω,x))⟫_ℝ
  have hi (i : Fin N) : Integrable (a i) ν₀ := (hw i).1
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hw i).2)

/-- Lemma 4.1(ii). The sum alone must be integrable in probability. -/
theorem family (hd : 2 ≤ d) (hP : ShellLaw d γ cstar P)
    {p : ℝ} (hp : 2 * d / ((d : ℝ) + 2) < p) (hp' : p < 2)
    (F : Fin N → ShellGradientL2 P) (q : Fin N → ShellSequence d → HilbertVec d)
    (h : ∀ i, F i ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ ∧
      MemLp (q i) (ENNReal.ofReal p) P.toMeasure ∧ SolenoidalRealization P (q i))
    (hf : Integrable (fun ω => ∑ i, ⟪q i ω, F i ω⟫_ℝ) P.toMeasure) :
    (∫ ω, ∑ i, ⟪q i ω, F i ω⟫_ℝ ∂P.toMeasure) = 0 := by
  choose u hu using fun i => exists_potential hP (h i).1
  have hsize (i : Fin N) := sublinear hd hP hp hp' (h i).1 (hu i)
  have hm (i : Fin N) := real_moments (b := fun R ω => centeredSize p R (u i ω))
    (hsize i).1 (hsize i).2
  obtain ⟨χ, hχ, hc, hs, h0, h1⟩ := cutoff (d := d)
  obtain ⟨C, hC, hD⟩ := gradient_bound hχ hc
  have hp1 := lower hd hp
  refine mean_zero (N := N) (X := fun i => fluxFactor C p (q i))
    (Y := fun i R ω => (centeredSize p R (u i ω)).toReal)
    (M := fun i => C * (1 + ∫ ω, ‖q i ω‖ ^ p ∂P.toMeasure))
    hP (hχ.continuous.memLp_top_of_hasCompactSupport hc _) h0 h1 hf
    (fun i R => factor_law hP hp1 (h i).2.1 C R)
    (fun i => factor_nonneg hC p (q i)) (fun i R hR => ((hm i).1 R hR).2)
    (fun i => (hm i).2) ?_
  intro R hR
  exact family_bound hχ hc hs hC hD hp1 hp' (fun i => (h i).2.2) hu hR
    (fun i => ((hm i).1 R hR).1)

end SpontaneousStochasticity.BlockExpansion.FluxTest

namespace SpontaneousStochasticity.BlockExpansion

/-- Lemma 4.1. Centered stationary potentials are sublinear in mean square at
the conjugate exponent. An integrable finite sum of pairings of stationary
gradients with locally square-integrable solenoidal fluxes has mean zero. -/
theorem fluxTest : fluxTestStmt := by
  intro d hd γ cstar P hP p hp hp'
  exact ⟨fun _ hF => ⟨FluxTest.exists_potential hP hF,
    fun _ hu => FluxTest.sublinear hd hP hp hp' hF hu⟩,
    fun _ F q h => FluxTest.family hd hP hp hp' F q h⟩

end SpontaneousStochasticity.BlockExpansion
