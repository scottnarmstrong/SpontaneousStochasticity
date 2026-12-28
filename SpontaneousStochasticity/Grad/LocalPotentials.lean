module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Grad.RealizationConvergence
import Homogenization.Sobolev.Foundations.CubeCoerciveH1
import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
import Homogenization.Sobolev.PotentialSolenoidalExact
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Local Sobolev realization of stationary potential fields

On a fixed cube the range of the weak gradient is closed by the mean-zero
Poincaré bound. Summable approximation in sample (L^2) then yields
almost-sure membership of each realization in that range.
-/

public section

namespace SpontaneousStochasticity.Grad

open Filter Homogenization MeasureTheory
open scoped ENNReal NNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem isClosed_cube_potential (n : ℤ) :
    IsClosed (PotentialSolenoidalExact.potential (openCubeSet (originCube d n)) :
      Set (HilbertVectorL2 (openCubeSet (originCube d n)))) := by
  let U := openCubeSet (originCube d n)
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isOpenBoundedConvexDomain_openCubeSet (originCube d n)).isFiniteMeasure_restrict_volume
  let hC := scaledOriginCubeMeanZeroH1CoerciveEstimate d n
  let L := H1CoerciveHilbert.gradientCLM (U := U)
  let K : ℝ≥0 := ⟨hC.constant + 1, add_nonneg hC.constant_nonneg zero_le_one⟩
  have hL : AntilipschitzWith K L := L.antilipschitz_of_bound (fun z =>
    H1CoerciveHilbert.norm_le_max_constant_one_mul_norm_gradient hC z)
  have he : Set.range L = (PotentialSolenoidalExact.potential U : Set (HilbertVectorL2 U)) := by
    ext G
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(H1CoerciveHilbert.toH1MeanZeroFunction z).toH1Function,
        H1CoerciveHilbert.toH1MeanZeroFunction_gradToHilbertVectorL2 z⟩
    · rintro ⟨w, rfl⟩
      refine ⟨w.toMeanZero.toH1CoerciveHilbertSpace, ?_⟩
      change H1CoerciveHilbert.gradient w.toMeanZero.toH1CoerciveHilbertSpace =
        w.gradToHilbertVectorL2
      rw [H1MeanZeroFunction.H1CoerciveHilbert_gradient_toH1CoerciveHilbertSpace]
      apply Lp.ext
      filter_upwards [w.toMeanZero.toH1Function.coeFn_gradToHilbertVectorL2,
        w.coeFn_gradToHilbertVectorL2] with x h₁ h₂
      rw [show (w.toMeanZero.gradToHilbertVectorL2 : Vec d → HilbertVec d) x =
        w.toMeanZero.toH1Function.gradToHilbertVectorL2 x from rfl, h₁, h₂]
      exact congrArg HilbertVec.ofVec (w.toMeanZero_grad x)
  rw [← he]
  exact hL.isClosed_range L.uniformContinuous

private theorem ae_local_potential_of_mem_span (hP : ShellLaw d gamma cstar P)
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {u : Lp (HilbertVec d) 2 P.toMeasure} (hu : u ∈ Submodule.span ℝ (shellPotentialGenerators P m))
    {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U) :
    ∀ᵐ ω ∂P.toMeasure, ∃ w : H1Function U,
      hilbertifyVecField w.grad =ᵐ[volumeMeasureOn U] shellRealization u ω := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, ψ, B, hg, hB, hψ, hc, he⟩ := hv
    have hg' := hg.mono m.2 le_rfl
    have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
    filter_upwards [ae_ae_shellRealization_congr hP he] with ω hω
    let w := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
      (contDiff_shellKernelAverage_realization hg' hB hψ' hc ω)
    refine ⟨w, ?_⟩
    filter_upwards [(ae_mono (Measure.restrict_le_self (s := U))) hω] with x hx
    rw [hx]
    apply HilbertVec.ext
    intro i
    exact fderiv_shellKernelAverage_apply_basis hg' hB hψ' hc ω x i
  | zero =>
    filter_upwards [ae_ae_shellRealization_congr hP
      (Lp.coeFn_zero (HilbertVec d) 2 P.toMeasure)] with ω hω
    refine ⟨0, ?_⟩
    filter_upwards [(ae_mono (Measure.restrict_le_self (s := U))) hω] with x hx
    exact hx.symm
  | add v w _ _ hv hw =>
    filter_upwards [hv, hw, ae_ae_shellRealization_congr hP (Lp.coeFn_add v w)] with ω hvω hwω heω
    obtain ⟨V, hV⟩ := hvω
    obtain ⟨W, hW⟩ := hwω
    refine ⟨V + W, ?_⟩
    filter_upwards [hV, hW, (ae_mono (Measure.restrict_le_self (s := U))) heω] with x h₁ h₂ h₃
    change hilbertifyVecField (V + W).grad x = shellRealization (v + w) ω x
    rw [h₃]
    change hilbertifyVecField (V + W).grad x =
      shellRealization v ω x + shellRealization w ω x
    rw [← h₁, ← h₂]
    rfl
  | smul c v _ hv =>
    filter_upwards [hv, ae_ae_shellRealization_congr hP (Lp.coeFn_smul c v)] with ω hvω heω
    obtain ⟨V, hV⟩ := hvω
    refine ⟨c • V, ?_⟩
    filter_upwards [hV, (ae_mono (Measure.restrict_le_self (s := U))) heω] with x h₁ h₂
    change hilbertifyVecField (c • V).grad x = shellRealization (c • v) ω x
    rw [h₂]
    change hilbertifyVecField (c • V).grad x = c • shellRealization v ω x
    rw [← h₁]
    rfl

/-- On one full-measure event, the realization of a stationary potential
field is an (H^1) gradient on every centered triadic cube. -/
theorem ae_local_potential_of_mem_shellPotentialSpace (hP : ShellLaw d gamma cstar P)
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {u : Lp (HilbertVec d) 2 P.toMeasure} (hu : u ∈ shellPotentialSpace P m) :
    ∀ᵐ ω ∂P.toMeasure, ∀ n : ℤ, ∃ w : H1Function (openCubeSet (originCube d n)),
      hilbertifyVecField w.grad =ᵐ[volumeMeasureOn (openCubeSet (originCube d n))]
        shellRealization u ω := by
  classical
  have hu' : u ∈ closure (Submodule.span ℝ (shellPotentialGenerators P m) : Set _) := hu
  let δ (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  have hδ (n : ℕ) : 0 < δ n :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have happ (n : ℕ) : ∃ v ∈ Submodule.span ℝ (shellPotentialGenerators P m), edist (v : Lp _ _ _) u < δ n := by
    obtain ⟨v, hv, hdist⟩ := EMetric.mem_closure_iff.1 hu' (δ n) (hδ n)
    exact ⟨v, hv, edist_comm u v ▸ hdist⟩
  choose v hv hdist using happ
  have hseries : (∑' n, edist (v n) u ^ (2 : ℕ)) ≠ ∞ := by
    have hle (n : ℕ) : edist (v n) u ^ (2 : ℕ) ≤ δ n := by
      have hh : edist (v n) u ≤ 1 :=
        (hdist n).le.trans (pow_le_one₀ zero_le (by norm_num))
      rw [pow_two]
      exact (mul_le_of_le_one_left zero_le hh).trans (hdist n).le
    exact ne_top_of_le_ne_top (by simp [δ]) (ENNReal.tsum_le_tsum hle)
  refine ae_all_iff.2 fun n => ?_
  let U := openCubeSet (originCube d n)
  have hU := isOpenBoundedConvexDomain_openCubeSet (originCube d n)
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hconv := ae_tendsto_shellRealization_L2 hP u v hseries (volumeMeasureOn U)
  have hpot := ae_all_iff.2 fun k => ae_local_potential_of_mem_span hP (hv k) hU
  filter_upwards [hconv, hpot] with ω hconvω hpotω
  obtain ⟨huω, hvω, hlim⟩ := hconvω
  have hmem (k : ℕ) : (hvω k).toLp (shellRealization (v k) ω) ∈
      PotentialSolenoidalExact.potential U := by
    obtain ⟨w, hw⟩ := hpotω k
    exact ⟨w, Lp.ext (w.coeFn_gradToHilbertVectorL2.trans (hw.trans (hvω k).coeFn_toLp.symm))⟩
  obtain ⟨w, hw⟩ := (isClosed_cube_potential (d := d) n).mem_of_tendsto hlim
    (Eventually.of_forall hmem)
  exact ⟨w, w.coeFn_gradToHilbertVectorL2.symm.trans (hw ▸ huω.coeFn_toLp)⟩

end SpontaneousStochasticity.Grad
