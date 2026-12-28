module

public import SpontaneousStochasticity.Gaussian.Field.SheetSeries
public import SpontaneousStochasticity.Gaussian.Field.Subsequence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # A common sheet limit on all compact boxes

We choose one increasing subsequence for all matrix entries and all closed boxes.
Restriction preserves the limits, so the box representatives give a spatial path in
local (L^2) for each noise sample in the measurable set of simultaneous convergence.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter Homogenization MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

private theorem exists_gaussianSheetSubsequence (d : ℕ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ᵐ ω ∂noiseLaw (GaussianNoiseIndex d), ∀ (R : ℕ) (i k : Fin d),
        Tendsto (fun n => gaussianSheetPartial R i k
          (gaussianCountablePrefix (gaussianBasisIndex d) (N n)) ω)
          atTop (𝓝 (gaussianSheetBoxLimit R i k ω)) := by
  let I := ℕ × Fin d × Fin d
  have h (p : I) := (tendstoInMeasure_gaussianSheetPartial p.1 p.2.1 p.2.2).comp
    (tendsto_gaussianCountablePrefix (gaussianBasisIndex d))
  obtain ⟨N, hN, hlim⟩ := exists_gaussianSubsequence h
  exact ⟨N, hN, hlim.mono fun _ hw R i k => hw (R, i, k)⟩

/-- Cutoffs of the common subsequence of the spatial Hilbert basis expansion. -/
noncomputable def gaussianSheetSubsequence (d : ℕ) : ℕ → ℕ :=
  (exists_gaussianSheetSubsequence d).choose

theorem strictMono_gaussianSheetSubsequence (d : ℕ) :
    StrictMono (gaussianSheetSubsequence d) :=
  (exists_gaussianSheetSubsequence d).choose_spec.1

/-- Basis indices used in the (n)th partial sum of the common subsequence. -/
@[expose] noncomputable def gaussianSheetSubsequencePrefix (d : ℕ) (n : ℕ) :
    Finset (gaussianBasisIndex d) :=
  gaussianCountablePrefix (gaussianBasisIndex d) (gaussianSheetSubsequence d n)

theorem tendsto_gaussianSheetSubsequencePrefix (d : ℕ) :
    Tendsto (gaussianSheetSubsequencePrefix d) atTop atTop :=
  (tendsto_gaussianCountablePrefix _).comp (strictMono_gaussianSheetSubsequence d).tendsto_atTop

/-- Samples on which the common subsequence converges in every box and matrix entry. -/
@[expose] noncomputable def gaussianSheetGood (d : ℕ) : Set (GaussianNoiseIndex d → ℝ) :=
  {ω | ∀ (R : ℕ) (i k : Fin d),
    Tendsto (fun n => gaussianSheetPartial R i k (gaussianSheetSubsequencePrefix d n) ω)
      atTop (𝓝 (gaussianSheetBoxLimit R i k ω))}

theorem ae_mem_gaussianSheetGood (d : ℕ) :
    ∀ᵐ ω ∂noiseLaw (GaussianNoiseIndex d), ω ∈ gaussianSheetGood d :=
  (exists_gaussianSheetSubsequence d).choose_spec.2

theorem noiseLaw_gaussianSheetGood (d : ℕ) :
    noiseLaw (GaussianNoiseIndex d) (gaussianSheetGood d) = 1 :=
  (measure_congr (eventuallyEqSet_univ.2 (ae_mem_gaussianSheetGood d))).trans measure_univ

theorem measurableSet_gaussianSheetGood (d : ℕ) : MeasurableSet (gaussianSheetGood d) := by
  unfold gaussianSheetGood
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun R => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun k => ?_
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (GaussianSheetL2 d R) := Lp.SecondCountableTopology
  exact measurableSet_tendsto_fun
    (fun n => (continuous_gaussianSheetPartial R i k
      (gaussianSheetSubsequencePrefix d n)).measurable)
    (measurable_gaussianSheetBoxLimit R i k)

private theorem gaussianSheetBox_mono (d : ℕ) {R S : ℕ} (h : R ≤ S) :
    gaussianSheetBox d R ⊆ gaussianSheetBox d S :=
  Metric.closedBall_subset_closedBall (Nat.cast_le.2 h)

private theorem gaussianSheetBox_measure_mono (d : ℕ) {R S : ℕ} (h : R ≤ S) :
    (volume : Measure (Vec d)).restrict (gaussianSheetBox d R) ≤
      volume.restrict (gaussianSheetBox d S) :=
  Measure.restrict_mono_set _ (gaussianSheetBox_mono d h)

private noncomputable def gaussianSheetRestrict {R S : ℕ} (h : R ≤ S) :
    GaussianSheetL2 d S →L[ℝ] GaussianSheetL2 d R :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by
    rw [one_smul]
    exact gaussianSheetBox_measure_mono d h)

private theorem gaussianSheetRestrict_ae {R S : ℕ} (h : R ≤ S) (f : GaussianSheetL2 d S) :
    gaussianSheetRestrict h f =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

private theorem gaussianSheetRestrict_partial {R S : ℕ} (h : R ≤ S) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) :
    gaussianSheetRestrict h (gaussianSheetPartial S i k s ω) = gaussianSheetPartial R i k s ω := by
  simp only [gaussianSheetPartial, map_sum, map_smul]
  refine Finset.sum_congr rfl fun r _ => congrArg (fun v => ω (i, k, r) • v) ?_
  apply Lp.ext
  exact (gaussianSheetRestrict_ae h _).trans
    (((Measure.absolutelyContinuous_of_le (gaussianSheetBox_measure_mono d h)).ae_eq
      (gaussianSheetCoeffLp_ae d S r)).trans (gaussianSheetCoeffLp_ae d R r).symm)

private theorem gaussianSheetBoxLimit_eq_ae {R S : ℕ} (h : R ≤ S) {ω}
    (hω : ω ∈ gaussianSheetGood d) (i k : Fin d) :
    gaussianSheetBoxLimit R i k ω =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)]
      gaussianSheetBoxLimit S i k ω := by
  have ht := ((gaussianSheetRestrict h).continuous.tendsto _).comp (hω S i k)
  simp only [Function.comp_def, gaussianSheetRestrict_partial] at ht
  rw [tendsto_nhds_unique (hω R i k) ht]
  exact gaussianSheetRestrict_ae h _

/-- A sheet representative assembled from the restrictions on closed boxes. -/
noncomputable def gaussianSheetPath (i k : Fin d) (ω : GaussianNoiseIndex d → ℝ) (w : Vec d) : ℝ :=
  gaussianSheetBoxLimit ⌈‖w‖⌉₊ i k ω w

theorem gaussianSheetPath_ae {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d)
    (R : ℕ) (i k : Fin d) :
    gaussianSheetPath i k ω =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)]
      gaussianSheetBoxLimit R i k ω := by
  let μ := (volume : Measure (Vec d)).restrict (gaussianSheetBox d R)
  have he (S : ℕ) :
      ∀ᵐ w ∂μ, w ∈ gaussianSheetBox d S →
        S ≤ R → gaussianSheetBoxLimit S i k ω w = gaussianSheetBoxLimit R i k ω w := by
    by_cases h : S ≤ R
    · have h' := (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (μ := volume)
        (s := gaussianSheetBox d R)))
      have hs := (ae_restrict_iff' (measurableSet_gaussianSheetBox d S)).mp
        (gaussianSheetBoxLimit_eq_ae h hω i k)
      exact h'.ae_le (hs.mono fun _ hw hwS _ => hw hwS)
    · exact Eventually.of_forall fun _ _ hle => (h hle).elim
  filter_upwards [ae_all_iff.2 he, ae_restrict_mem (measurableSet_gaussianSheetBox d R)] with w hw hwR
  apply hw ⌈‖w‖⌉₊
  · exact (show dist w 0 ≤ (⌈‖w‖⌉₊ : ℝ) by rw [dist_zero_right]; exact Nat.le_ceil _)
  · exact Nat.ceil_le.2 (by simpa only [gaussianSheetBox, Metric.mem_closedBall, dist_zero_right]
      using hwR)

/-- Every compact set lies in one of the integer-radius boxes. -/
theorem exists_subset_gaussianSheetBox {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ R : ℕ, K ⊆ gaussianSheetBox d R := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  exact ⟨⌈r⌉₊, hr.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil r))⟩

theorem locallyIntegrable_gaussianSheetPath {ω : GaussianNoiseIndex d → ℝ}
    (hω : ω ∈ gaussianSheetGood d) (i k : Fin d) :
    LocallyIntegrable (gaussianSheetPath i k ω) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := exists_subset_gaussianSheetBox hK
  refine IntegrableOn.mono_set ?_ hR
  exact ((Lp.memLp (gaussianSheetBoxLimit R i k ω)).integrable (by norm_num)).congr
    (gaussianSheetPath_ae hω R i k).symm

end SpontaneousStochasticity.Gaussian
