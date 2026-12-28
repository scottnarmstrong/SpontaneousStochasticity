module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
public import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
import SpontaneousStochasticity.Composite.CutoffTileTransport
import SpontaneousStochasticity.Composite.CutoffEllipticity
import SpontaneousStochasticity.Composite.DefectTiling
import SpontaneousStochasticity.Tiling.Ellipticity
import Algsuperdiff.Section3.Provider.Multiscale.BigLambdaSensitivity
import Algsuperdiff.Section3.Provider.BadEvents.LambdaCovariance
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Cutoff moments above the scale of the tiles -/

public section

namespace SpontaneousStochasticity.BlockExpansion.CutoffFields

open Homogenization Homogenization.Book.Ch02 MeasureTheory CoarseObservables Composite
open Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section3.Provider.Multiscale

variable {d : ℕ}

private theorem tiled_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Q : TriadicCube d) (k : ℕ) {r : ℤ} (hr : Q.scale - (k : ℤ) = r)
    {C p A : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hX₀ : ∀ ω, 0 ≤ X ω)
    (Y : TriadicCube d → Ω → ℝ) (hY₀ : ∀ W ω, 0 ≤ Y W ω)
    (hdom : ∀ ω, X ω ≤ C * finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ)))
      (fun W => Y W ω))
    (hY : ∀ W, W.scale = r → eLpNorm (Y W) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * (3 ^ (d * k) * A)) := by
  let T := descendantsAtScale Q (Q.scale - (k : ℤ))
  have hk := sub_le_self Q.scale (Int.natCast_nonneg k)
  have ht : T.Nonempty := descendantsAtScale_nonempty Q hk
  have hc : T.card = 3 ^ (d * k) := by
    unfold T
    rw [descendantsAtScale_eq_descendantsAtDepth Q hk, descendantsAtDepth_card,
      show (Q.scale - (Q.scale - (k : ℤ))).toNat = k by omega, pow_mul]
  let S := ∑ W ∈ T, Y W
  have hS (ω : Ω) : ‖X ω‖ ≤ (C • S) ω := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hX₀ ω)]
    refine (hdom ω).trans (mul_le_mul_of_nonneg_left (finsetSupReal_le T ht ?_) hC)
    intro W hW
    simp only [S, Finset.sum_apply]
    exact Finset.single_le_sum (fun V _ => hY₀ V ω) hW
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  refine (eLpNorm_mono_real hX hS).trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC,
    ENNReal.ofReal_mul hC]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ W ∈ T, eLpNorm (Y W) (ENNReal.ofReal p) μ := eLpNorm_sum_le hp'
    _ ≤ ∑ _W ∈ T, ENNReal.ofReal A := Finset.sum_le_sum fun W hW =>
      hY W ((descendant_scale_eq_of_mem_descendantsAtScale hW).trans hr)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      norm_num

variable [NeZero d]

private theorem ellipticity_nonneg (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (S : Set.Ioi (0 : ℝ)) {s : ℝ} (hs : 0 < s) :
    0 ≤ relativeCoarseEllipticity Q a s S :=
  add_nonneg (mul_nonneg (inv_nonneg.mpr S.2.le) (LambdaSq_nonneg Q a hs (by norm_num)))
    (mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg Q a hs (by norm_num))))

private theorem ellipticity_measurable (M : ABKModel d) (n r : ℤ)
    (S : Set.Ioi (0 : ℝ)) {s : ℝ} (hs : 0 < s) :
    Measurable (fun ω => relativeCoarseEllipticity (originCube d n)
      (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) s S) := by
  let q : CoarseEllipticityExponent := .finite ⟨1, le_rfl⟩
  simp_rw [cutoff_relativeEllipticity_eq M n r hs S]
  exact (measurable_const.mul (Observable.measurable_cutoffUpperEllipticity M n r s hs q)).add
    (measurable_const.mul (Observable.measurable_cutoffLowerEllipticityInv M n r s hs q))

/-- The order-p norm of relative ellipticity grows by at most a fixed
multiple of the number of tiles, uniformly in the depth and the order. -/
theorem ellipticity_tiling (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ABKModel d) (r : ℤ) (S : Set.Ioi (0 : ℝ))
      (p A : ℝ), 1 ≤ p →
      let Z := fun n s ω => relativeCoarseEllipticity (originCube d n)
        (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) s S
      let μ := (Cutoff.cutoffSampleLaw M).toMeasure
      eLpNorm (Z r (1 / 64)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A →
      ∀ k : ℕ, eLpNorm (Z (r + k) (1 / 32)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K * (3 ^ (d * k) * A)) := by
  obtain ⟨C, hC, htile⟩ := Tiling.tiling_part_iii (s := 1 / 32) (s' := 1 / 64)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro M r S p A hp Z μ hZ k
  let Q := originCube d (r + k)
  let a := Cutoff.coefficientCutoffTriadicCoeffFamily M r
  let Y := fun W ω => relativeCoarseEllipticity W (a ω) (1 / 64) S
  have hr : Q.scale - (k : ℤ) = r := add_sub_cancel_right r _
  refine tiled_norm Q k hr (by positivity) hp
    (ellipticity_measurable M _ r S (by norm_num)).aestronglyMeasurable
    (fun ω => ellipticity_nonneg Q (a ω) S (by norm_num)) Y
    (fun W ω => ellipticity_nonneg W (a ω) S (by norm_num))
    (fun ω => (htile Q k (a ω)).2.2 S) ?_
  intro W hW
  let T := Cutoff.translateCutoffSample (triadicCubeShift W)
  have ht : MeasurePreserving T μ μ :=
    ⟨Cutoff.measurable_translateCutoffSample _, Cutoff.map_translateCutoffSample_cutoffSampleLaw M _⟩
  have he : Y W = Z r (1 / 64) ∘ T := by
    funext ω
    dsimp only [Y, Z, T, a, Function.comp_apply, relativeCoarseEllipticity]
    rw [LambdaSq_cutoff_translateCutoffSample, lambdaSq_cutoff_translateCutoffSample, hW]
  rw [he, eLpNorm_comp_measurePreserving
    (ellipticity_measurable M r r S (by norm_num)).aestronglyMeasurable ht]
  exact hZ

private theorem defect_nonneg (M : ABKModel d) (r : ℤ) (Q : TriadicCube d)
    (S : Set.Ioi (0 : ℝ)) {s : ℝ} (hs : 0 < s) (ω : Cutoff.CutoffSample d) :
    0 ≤ HomogenizationErrorOnCube Q s .infinity (.finite 2)
      (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) (scalarMatrix S.1) := by
  rw [homogenizationErrorOnCube_translateCutoffSample]
  have h := Observable.cutoffHomogenizationErrorRaw_nonneg M r Q.scale hs S
    (Cutoff.translateCutoffSample (triadicCubeShift Q) ω)
  exact h.trans_eq (Observable.cutoffHomogenizationErrorRaw_characterization M r Q.scale s S _)

private theorem defect_aestronglyMeasurable (M : ABKModel d) (r n : ℤ)
    (S : Set.Ioi (0 : ℝ)) {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable (fun ω => HomogenizationErrorOnCube (originCube d n)
      s .infinity (.finite 2) (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω)
      (scalarMatrix S.1)) (Cutoff.cutoffSampleLaw M).toMeasure := by
  have hm := Observable.measurable_cutoffHomogenizationErrorRepresentative M r n hs S
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [Observable.cutoffHomogenizationErrorRaw_ae_eq_representative M r n hs S]
    with ω hω
  exact hω.symm.trans (Observable.cutoffHomogenizationErrorRaw_characterization M r n s S ω)

/-- The order-p bound for the measurable cutoff defect on one tile controls
the literal error on any larger cube with the same factor per tile. -/
theorem defect_tiling (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ABKModel d) (r : ℤ) (p A : ℝ), 1 ≤ p →
      let X := Observable.cutoffHomogenizationError M r ⟨1 / 64, by norm_num⟩
      let μ := (Cutoff.cutoffSampleLaw M).toMeasure
      eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A →
      ∀ k : ℕ, eLpNorm (fun ω => HomogenizationErrorOnCube (originCube d (r + k))
        (1 / 32) .infinity (.finite 2) (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω)
        (scalarMatrix (Annealed.sigmaBar M r : ℝ))) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (K * (3 ^ (d * k) * A)) := by
  obtain ⟨C, hC, htile⟩ := cutoff_defect_tiling (u := 1 / 64) (v := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro M r p A hp X μ hX k
  let Q := originCube d (r + k)
  let a := Cutoff.coefficientCutoffTriadicCoeffFamily M r
  let S := Annealed.sigmaBar M r
  let Y := fun W ω => HomogenizationErrorOnCube W (1 / 64) .infinity (.finite 2)
    (a ω) (scalarMatrix S.1)
  have hr : Q.scale - (k : ℤ) = r := add_sub_cancel_right r _
  refine tiled_norm Q k hr hC.le hp (defect_aestronglyMeasurable M r _ S (by norm_num))
    (defect_nonneg M r Q S (by norm_num)) Y
    (fun W => defect_nonneg M r W S (by norm_num)) (fun ω => htile Q k (a ω) S) ?_
  intro W hW
  let T := Cutoff.translateCutoffSample (triadicCubeShift W)
  have ht : MeasurePreserving T μ μ :=
    ⟨Cutoff.measurable_translateCutoffSample _, Cutoff.map_translateCutoffSample_cutoffSampleLaw M _⟩
  have he : Y W =ᵐ[μ] X ∘ T := by
    have h := cutoff_tile_defect_ae_eq M W ⟨1 / 64, by norm_num⟩
    dsimp only at h
    rw [hW] at h
    exact h
  have hm : Measurable X := Observable.measurable_cutoffHomogenizationError M r _
  rw [eLpNorm_congr_ae he, eLpNorm_comp_measurePreserving hm.aestronglyMeasurable ht]
  exact hX

end SpontaneousStochasticity.BlockExpansion.CutoffFields
