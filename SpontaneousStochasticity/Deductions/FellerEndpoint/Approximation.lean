module

public import SpontaneousStochasticity.Deductions.FellerEndpoint.Local
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Occupation
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Exhaustion
import SpontaneousStochasticity.Deductions.FellerEndpoint.LocalData
import SpontaneousStochasticity.Deductions.FellerEndpoint.LocalL2
public import SpontaneousStochasticity.Deductions.FellerEndpoint.WeightLower
import SpontaneousStochasticity.Deductions.FellerEndpoint.PathLimits
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Classical.CubeGeometry
import MarkovProcess.Path.Exhaustion
import SpontaneousStochasticity.Contain.Oscillation
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.CoarseGraining.ThetaEllipticity
import SpontaneousStochasticity.Contain.HalfCube
import SpontaneousStochasticity.Contain.DecayArithmetic
import SpontaneousStochasticity.Contain.MoserLocal
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.CompactConvergence
import SpontaneousStochasticity.Gauge.Covariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Modulus.StreamBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.Data.Finset.Lattice.Fold
import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Markov.TestError
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.MeasurableIntegral
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # Local weak approximations of bounded whole-space resolvents -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Function Algsuperdiff.Frozen.Assumptions CurrentResults Filter Homogenization MeasureTheory TopologicalSpace Set Yaglom Energyform
open MarkovProcess MarkovProcess.Semigroup DivergenceFormProcess.Form
open scoped BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Interfaces.Closed Interfaces.Gridselect Interfaces.Occupation

/-- Weak compactness at each viscosity gives the local equation and energy
estimate for the full potential before viscosity tends to zero. -/
theorem local_approximation [NeZero d] (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hA L) (j : A)
    {ν : ℕ → PosReal} (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    (M : ℕ+) (f u : Vec d →ᵇ ℝ)
    (hu : ∀ x, energyform_pathLaplace (L j) ⊤ (⟨1, zero_lt_one⟩ : PositiveShift) f x = u x)
    (T A₀ : ℝ) (K : ℕ → ℝ) (B : ℝ → ℝ)
    (hB : ∀ r, 0 ≤ B r) (hK : ∀ i, 1 ≤ K i ∧ K i ≤ T)
    (hb : ∀ i, GradientBounds hg ⟨j.1, hA j.2⟩ (ν i) M (K i) (5 * γ / 4) A₀ B)
    {Acc : Set (ShellSequence d)} (hcc : isClosedCubeEvent hd hg P Acc)
    (hj : ShellField.negateSequence j.1 ∈ Acc)
    (hzero : zeroKilledResolventExistsUniqueStmt) (hid : killedIdentificationStmt)
    (hmono : type_of% (@Resolvent.killedWeak_domain_mono))
    (hvis : ∀ s ν, IsViscousPathFamily hg s ν (Viscous.livePathLawFor hd hg s ν)) :
    ∃ (f₂ u₂ : ScalarL2 (triadicCube d M : Set (Vec d))),
      (⇑f₂ =ᵐ[volume.restrict (triadicCube d M : Set (Vec d))] f) ∧
      (⇑u₂ =ᵐ[volume.restrict (triadicCube d M : Set (Vec d))] u) ∧
      Nonempty (LocalApproximation hg ⟨j.1, hA j.2⟩ (triadicCube d M) ν f₂ u₂) := by
  let G := triadicCube d M
  let μ := volume.restrict (G : Set (Vec d))
  let s : OmegaReg d γ := ⟨j.1, hA j.2⟩
  let j' : A := ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩
  let V (i : ℕ) := Viscous.livePathLawFor hd hg s (ν i)
  let Vr (i : ℕ) := Viscous.livePathLawFor hd hg (Gauge.negateOmegaReg s) (ν i)
  have hVr (i : ℕ) : Vr i = Viscous.livePathLawFor hd hg ⟨j'.1, hA j'.2⟩ (ν i) := rfl
  let : IsFiniteMeasure μ := (CurrentResults.Defects.cube_domain d M).isFiniteMeasure_restrict_volume
  have hf₂ : MemLp f 2 μ := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
  have hu₂ : MemLp u 2 μ := MemLp.of_bound u.continuous.aestronglyMeasurable ‖u‖ (.of_forall u.norm_coe_le_norm)
  let f₂ := hf₂.toLp _
  let u₂ := hu₂.toLp _
  obtain ⟨η, hηc, hηsupp, hη, hηone⟩ := cube_cutoff (d := d) M
  let O := interior {x | η x = 1}
  have hOQ : O ⊆ (triadicCube d (M+1) : Set (Vec d)) := by
    intro x hx
    apply hηsupp
    apply subset_tsupport
    exact mem_support.mpr (by rw [show η x = 1 from interior_subset (s := {x : Vec d | η x = 1}) hx]; norm_num)
  obtain ⟨b, hbpos, hbnd⟩ := killedMean_uniform_lower hd hg hL j' hν (cube_closure_compact M)
    hηone isOpen_interior (M+1) hOQ η hη (fun x hx => interior_subset (s := {x : Vec d | η x = 1}) hx)
    hηsupp hcc hj hzero hid hvis
  let good (i : ℕ) : Prop := ∀ x ∈ (G : Set (Vec d)), b ≤ killedMean (Vr i) (triadicCube d (M+1)) 2 η x
  have hgood : ∀ᶠ i in atTop, good i := hbnd.mono fun i hi x hx => by
    rw [hVr]
    exact hi x (subset_closure hx)
  have hlow (i : ℕ) : ∃ c : ℝ, 0 < c ∧
      (∀ x ∈ (G : Set (Vec d)), c ≤ killedMean (Vr i) (triadicCube d (M+1)) 2 η x) ∧
      (good i → c = b) := by
    by_cases h : good i
    · exact ⟨b, hbpos, h, fun _ => rfl⟩
    obtain ⟨c, hc, hlow⟩ := fixed_lower hg (Gauge.negateOmegaReg s) (ν i)
      (hvis _ _) (cube_closure_compact M) hηone isOpen_interior (M+1) hOQ η hη
      (fun x hx => interior_subset (s := {x : Vec d | η x = 1}) hx)
    exact ⟨c, hc, fun x hx => hlow x (subset_closure hx), fun hi => (h hi).elim⟩
  choose c hc hlow hcb using hlow
  let D (i : ℕ) := (∫ x, η x) * ‖f‖ ^ 2 / c i
  let N (n : ℕ) : ℕ+ := ⟨M.val+n+1, by omega⟩
  have hMN (n : ℕ) : M+1 ≤ N n := by change M.val+1 ≤ M.val+n+1; omega
  have hex (i n : ℕ) : ∃ w : H1Function (G : Set (Vec d)),
      IsScalarForcedWeakSolution (fun x => (ν i).1 • (1 : Mat d) + anchoredStream hg s x)
        (G : Set (Vec d)) (fun x => f x - w x) w ∧
      (∀ᵐ x ∂μ, w.toScalarL2 x = killedMean (V i) (triadicCube d (N n)) 1 f x) ∧
      2 * (ν i).1 * ‖w.gradToHilbertVectorL2‖ ^ 2 ≤ D i := by
    exact restricted_killed_energy hg s (ν i) (hvis _ _) (hvis _ _) M (N n)
      (hMN n) f η hη hηsupp (c i) (hc i) (hlow i) hmono
  choose w hw hwval hwe using hex
  have hVmeas (i : ℕ) : Measurable (V i) := by
    obtain ⟨_, h⟩ := (hvis s (ν i)).1
    exact h.1
  let full (i : ℕ) := energyform_pathLaplace (V i) ⊤ (⟨1, zero_lt_one⟩ : PositiveShift) f
  have hfull (i : ℕ) : MemLp (full i) 2 μ :=
    MemLp.of_bound (measurable_energyform_pathLaplace (V i) (hVmeas i) ⊤ ⟨1, zero_lt_one⟩ f).aestronglyMeasurable
      ‖f‖ (.of_forall fun x => by
        simpa using norm_energyform_pathLaplace_le (V i) ⊤ (⟨1, zero_lt_one⟩ : PositiveShift) f x)
  let z (i : ℕ) := (hfull i).toLp (full i)
  have hwb (i n : ℕ) : ∀ᵐ x ∂μ, |(w i n).toScalarL2 x| ≤ ‖f‖ := by
    filter_upwards [hwval i n] with x hx
    rw [hx]
    simpa only [Real.norm_eq_abs, inv_one, mul_one] using killedMean_bound (V i) (triadicCube d (N n)) zero_lt_one f x
  have hzb (i : ℕ) : ∀ᵐ x ∂μ, |z i x| ≤ ‖f‖ := by
    filter_upwards [(hfull i).coeFn_toLp] with x hx
    rw [hx]
    simpa only [Real.norm_eq_abs, inv_one, one_mul] using norm_energyform_pathLaplace_le (V i) ⊤ (⟨1, zero_lt_one⟩ : PositiveShift) f x
  have hfix (i : ℕ) : Tendsto (fun n => (w i n).toScalarL2) atTop (𝓝 (z i)) := by
    apply local_L2_tendsto _ _ ‖f‖ (hzb i) (hwb i)
    filter_upwards [ae_all_iff.mpr (hwval i), (hfull i).coeFn_toLp] with x hx hzx
    have hh : Tendsto (fun n => killedMean (V i) (triadicCube d (N n)) 1 f x)
        atTop (𝓝 (full i x)) :=
      (killedMean_exhaustion (V i) (hVmeas i) ⟨1, zero_lt_one⟩ f x).comp
        (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_left n M.val) tendsto_id)
    rw [← hzx] at hh
    exact hh.congr (fun n => (hx n).symm)
  have hfullWeak (i : ℕ) := exhaustion_limit hg s (ν i)
    (CurrentResults.Defects.cube_domain d M) (w i) f₂ (z i)
    (fun n => (hw i n).congr_datum (hf₂.coeFn_toLp.mono fun x hx => congrArg (· - w i n x) hx))
    (hfix i) _ (D i) (fun n => local_L2_bound _ _ (hwb i n)) (hwe i)
  choose w₀ heq hweak henergy using hfullWeak
  have huB : ∀ᵐ x ∂μ, |u₂ x| ≤ max ‖f‖ ‖u‖ := by
    filter_upwards [hu₂.coeFn_toLp] with x hx
    rw [hx]
    exact (u.norm_coe_le_norm x).trans (le_max_right _ _)
  have hzlim : Tendsto z atTop (𝓝 u₂) := by
    apply local_L2_tendsto _ _ (max ‖f‖ ‖u‖) huB
      (fun i => (hzb i).mono fun _ hx => hx.trans (le_max_left _ _))
    filter_upwards [ae_all_iff.mpr (fun i => (hfull i).coeFn_toLp), hu₂.coeFn_toLp] with x hx hxu
    have H := discounted_limit hd hg hL j hν ⟨1, zero_lt_one⟩ f x
    rw [hu x, ← hxu] at H
    exact H.congr (fun i => (hx i).symm)
  have hwlim : Tendsto (fun i => (w₀ i).toScalarL2) atTop (𝓝 u₂) := by
    simp_rw [heq]
    exact hzlim
  have hwf (i : ℕ) : ‖(w₀ i).toScalarL2‖ ≤ (eLpNorm (fun _ : Vec d => ‖f‖) 2 μ).toReal := by
    rw [heq]
    exact local_L2_bound _ _ (hzb i)
  let D₀ := (∫ x, η x) * ‖f‖ ^ 2 / b
  have hEevent : ∀ᶠ i in atTop, 2 * (ν i).1 * ‖(w₀ i).gradToHilbertVectorL2‖ ^ 2 ≤ D₀ := by
    filter_upwards [hgood] with i hi
    simpa only [D, hcb i hi] using henergy i
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hEevent
  let E (i : ℕ) := 2 * (ν i).1 * ‖(w₀ i).gradToHilbertVectorL2‖ ^ 2
  have hEpos (i : ℕ) : 0 ≤ E i :=
    mul_nonneg (mul_nonneg (by norm_num) (ν i).2.le) (sq_nonneg _)
  let E₀ := max D₀ (∑ i ∈ Finset.range i₀, E i)
  have hE₀ : 0 ≤ E₀ := (Finset.sum_nonneg fun i _ => hEpos i).trans (le_max_right _ _)
  have hEall (i : ℕ) : E i ≤ E₀ := by
    by_cases h : i₀ ≤ i
    · exact (hi₀ i h).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun j _ => hEpos j)
        (Finset.mem_range.mpr (lt_of_not_ge h))).trans (le_max_right _ _)
  let R := max ‖f₂‖ (max ((eLpNorm (fun _ : Vec d => ‖f‖) 2 μ).toReal) (Real.sqrt E₀))
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
  have hRf : ‖f₂‖ ≤ R := le_max_left _ _
  have hRv (i : ℕ) : ‖(w₀ i).toScalarL2‖ ≤ R :=
    (hwf i).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hsqrt : Real.sqrt E₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hRE (i : ℕ) : E i ≤ R ^ 2 :=
    (hEall i).trans ((Real.sq_sqrt hE₀).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2))
  choose J hJ hsource using fun i => local_physical hg s (ν i)
    (CurrentResults.Defects.cube_domain d M) f₂ (w₀ i) (hweak i)
  have hJnorm (i : ℕ) : ‖(J i).1.2‖ ≤ 2 * R := by
    have he : (J i).1.2 = f₂ - (w₀ i).toScalarL2 := by
      apply Lp.ext
      filter_upwards [hsource i, Lp.coeFn_sub f₂ (w₀ i).toScalarL2] with x hx hy
      exact hx.trans hy.symm
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hRf (hRv i))
  have hgrad (i : ℕ) (l : Fin d) := local_gradient_component hg s (ν i) M hB
    ((zero_le_one : (0 : ℝ) ≤ 1).trans (hK i).1) (hK i).2 hR (hb i) (w₀ i) (J i)
    (hJnorm i) ((local_current_energy hg s (ν i) M (w₀ i) (J i) (hJ i)).trans (hRE i)) l
  exact ⟨f₂, u₂, hf₂.coeFn_toLp, hu₂.coeFn_toLp, ⟨⟨w₀, J, hwlim, R, hR, hRv, hRE,
    hJ, hsource, _, hgrad⟩⟩⟩

end

end SpontaneousStochasticity.Deductions.FellerEndpoint
