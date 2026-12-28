module

public import SpontaneousStochasticity.Gaussian.Noise.Process
public import Homogenization.Ambient.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Antisymmetric matrix white noise

The scalar basis belongs to spatial Lebesgue (L^2). The isonormal process on the
square-summable array of basis coefficients supplies independent noise in each ordered
matrix entry. The antisymmetric projection is normalized to give unit variance in each
off-diagonal entry.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Function Homogenization MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace lp

/-- The spatial test space for one entry of the matrix white noise. -/
noncomputable abbrev GaussianSpatialL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Vec d))

/-- The support subtype of a fixed Hilbert basis of spatial (L^2). -/
@[expose] noncomputable def gaussianBasisIndex (d : ℕ) : Type :=
  (exists_hilbertBasis (𝕜 := ℝ) (E := GaussianSpatialL2 d)).choose

/-- A fixed Hilbert basis of spatial (L^2). -/
noncomputable def gaussianSpatialBasis (d : ℕ) :
    HilbertBasis (gaussianBasisIndex d) ℝ (GaussianSpatialL2 d) :=
  (exists_hilbertBasis (𝕜 := ℝ) (E := GaussianSpatialL2 d)).choose_spec.choose

instance gaussianBasisIndex_countable (d : ℕ) : Countable (gaussianBasisIndex d) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (GaussianSpatialL2 d) := Lp.SecondCountableTopology
  let b := gaussianSpatialBasis d
  let U := fun i => Metric.ball (b i) (1 / 2)
  have hdis : Pairwise (Disjoint on U) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hi hj => ?_
    have hdist : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.norm_eq_one i,
        b.orthonormal.norm_eq_one j, b.orthonormal.inner_eq_zero hij]
      norm_num
    have hlt : dist (b i) (b j) < 1 := by
      have hi' := Metric.mem_ball.1 hi
      have hj' := Metric.mem_ball.1 hj
      linarith [dist_triangle_left (b i) (b j) z]
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  exact hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.2 (by norm_num))

/-- The independent standard normal coordinates of the matrix noise. -/
abbrev GaussianNoiseIndex (d : ℕ) := Fin d × Fin d × gaussianBasisIndex d

/-- The ordered matrix-entry basis coefficient space. -/
abbrev GaussianNoiseL2 (d : ℕ) := ℓ²(GaussianNoiseIndex d, ℝ)

/-- The coordinate Hilbert basis of the array of basis coefficients. -/
noncomputable def gaussianNoiseBasis (d : ℕ) :
    HilbertBasis (GaussianNoiseIndex d) ℝ (GaussianNoiseL2 d) :=
  .ofRepr (LinearIsometryEquiv.refl ℝ _)

theorem gaussianNoiseBasis_repr {d : ℕ} (f : GaussianNoiseL2 d) (r : GaussianNoiseIndex d) :
    ⟪gaussianNoiseBasis d r, f⟫_ℝ = f r := by
  rw [← HilbertBasis.repr_apply_apply, gaussianNoiseBasis]
  rfl

/-- Place the scalar test coefficients in a single ordered matrix entry. -/
noncomputable def gaussianNoiseEntryTest {d : ℕ} (i k : Fin d) (f : GaussianSpatialL2 d) :
    GaussianNoiseL2 d := by
  classical
  refine ⟨fun r => if r.1 = i ∧ r.2.1 = k then (gaussianSpatialBasis d).repr f r.2.2 else 0,
    memℓp_gen ?_⟩
  apply (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).2
  refine ⟨fun l => ?_, (hasSum_fintype _).summable⟩
  apply (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).2
  refine ⟨fun m => ?_, (hasSum_fintype _).summable⟩
  change Summable (fun r : gaussianBasisIndex d =>
    ‖if l = i ∧ m = k then (gaussianSpatialBasis d).repr f r else 0‖ ^ (2 : ℝ≥0∞).toReal)
  by_cases h : l = i ∧ m = k
  · simp only [ite_eq_left h]
    exact (lp.memℓp ((gaussianSpatialBasis d).repr f)).summable (by norm_num)
  · simp [h]

theorem gaussianNoiseEntryTest_apply {d : ℕ} (i k l m : Fin d) (f : GaussianSpatialL2 d)
    (r : gaussianBasisIndex d) :
    gaussianNoiseEntryTest i k f (l, m, r) =
      if l = i ∧ m = k then ⟪gaussianSpatialBasis d r, f⟫_ℝ else 0 := by
  unfold gaussianNoiseEntryTest
  simp only [HilbertBasis.repr_apply_apply]

private theorem inner_gaussianNoiseEntryTest {d : ℕ} (i k l m : Fin d)
    (f g : GaussianSpatialL2 d) :
    ⟪gaussianNoiseEntryTest i k f, gaussianNoiseEntryTest l m g⟫_ℝ =
      (if i = l ∧ k = m then 1 else 0) * ⟪f, g⟫_ℝ := by
  let F := gaussianNoiseEntryTest i k f
  let G := gaussianNoiseEntryTest l m g
  let u := fun r : GaussianNoiseIndex d => ⟪F r, G r⟫_ℝ
  have hs : Summable u := lp.summable_inner F G
  have hrow (p : Fin d) : Summable (fun z => u (p, z)) := by
    apply hs.comp_injective
    exact fun _ _ h => congrArg Prod.snd h
  have hcell (p q : Fin d) : Summable (fun r => u (p, q, r)) := by
    apply (hrow p).comp_injective
    exact fun _ _ h => congrArg Prod.snd h
  have he (p q : Fin d) :
      ∑' r, u (p, q, r) =
        if (p = i ∧ q = k) ∧ (p = l ∧ q = m) then ⟪f, g⟫_ℝ else 0 := by
    change ∑' r, ⟪gaussianNoiseEntryTest i k f (p, q, r),
      gaussianNoiseEntryTest l m g (p, q, r)⟫_ℝ = _
    simp only [gaussianNoiseEntryTest_apply]
    by_cases h₁ : p = i ∧ q = k
    · by_cases h₂ : p = l ∧ q = m
      · simp only [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (And.intro h₁ h₂)]
        simpa only [Real.inner_apply, mul_comm, real_inner_comm f (gaussianSpatialBasis d _)]
          using ((gaussianSpatialBasis d).hasSum_inner_mul_inner f g).tsum_eq
      · simp only [ite_eq_right h₂, inner_zero_right, tsum_zero]
        exact (ite_eq_right (fun h : (_ ∧ _) ∧ (_ ∧ _) => h₂ h.2)).symm
    · simp only [ite_eq_right h₁, inner_zero_left, tsum_zero]
      exact (ite_eq_right (fun h : (_ ∧ _) ∧ (_ ∧ _) => h₁ h.1)).symm
  change ⟪F, G⟫_ℝ = _
  rw [← (lp.hasSum_inner F G).tsum_eq, hs.tsum_prod' hrow, tsum_fintype]
  simp_rw [fun p => (hrow p).tsum_prod' (hcell p), tsum_fintype, he]
  classical
  by_cases h : i = l ∧ k = m
  · rcases h with ⟨rfl, rfl⟩
    simp [ite_and]
  · have hz (p q : Fin d) : ¬((p = i ∧ q = k) ∧ (p = l ∧ q = m)) :=
      fun H => h ⟨H.1.1.symm.trans H.2.1, H.1.2.symm.trans H.2.2⟩
    simp [hz, h]

/-- The antisymmetric test in the coefficient space, with the normalization of standard noise. -/
@[expose] noncomputable def matrixNoiseTest {d : ℕ} (i k : Fin d) (f : GaussianSpatialL2 d) :
    GaussianNoiseL2 d :=
  (1 / Real.sqrt 2) • (gaussianNoiseEntryTest i k f - gaussianNoiseEntryTest k i f)

/-- Evaluate the entry of antisymmetric white noise against a spatial test. -/
@[expose] noncomputable def matrixNoiseValue {d : ℕ} (i k : Fin d) (f : GaussianSpatialL2 d) :
    (GaussianNoiseIndex d → ℝ) → ℝ :=
  isonormalValue (gaussianNoiseBasis d) (matrixNoiseTest i k f)

theorem measurable_matrixNoiseValue {d : ℕ} (i k : Fin d) (f : GaussianSpatialL2 d) :
    Measurable (matrixNoiseValue i k f) :=
  measurable_isonormalValue _ _

theorem memLp_matrixNoiseValue {d : ℕ} (i k : Fin d) (f : GaussianSpatialL2 d) :
    MemLp (matrixNoiseValue i k f) 2 (noiseLaw (GaussianNoiseIndex d)) :=
  memLp_isonormalValue _ _

theorem integral_matrixNoiseValue {d : ℕ} (i k : Fin d) (f : GaussianSpatialL2 d) :
    ∫ ω, matrixNoiseValue i k f ω ∂noiseLaw (GaussianNoiseIndex d) = 0 :=
  integral_isonormalValue _ _

/-- The covariance of two antisymmetric coefficient tests. -/
theorem inner_matrixNoiseTest {d : ℕ} (i k l m : Fin d) (f g : GaussianSpatialL2 d) :
    ⟪matrixNoiseTest i k f, matrixNoiseTest l m g⟫_ℝ =
      ((if i = l ∧ k = m then 1 else 0) - (if i = m ∧ k = l then 1 else 0)) * ⟪f, g⟫_ℝ := by
  simp only [matrixNoiseTest, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_gaussianNoiseEntryTest]
  simp only [@and_comm (k = l) (i = m), @and_comm (k = m) (i = l)]
  have h : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The second cross moment of two matrix-noise variables. -/
theorem integral_mul_matrixNoiseValue {d : ℕ} (i k l m : Fin d) (f g : GaussianSpatialL2 d) :
    ∫ ω, matrixNoiseValue i k f ω * matrixNoiseValue l m g ω
      ∂noiseLaw (GaussianNoiseIndex d) =
      ((if i = l ∧ k = m then 1 else 0) - (if i = m ∧ k = l then 1 else 0)) * ⟪f, g⟫_ℝ :=
  (integral_mul_isonormalValue _ _ _).trans (inner_matrixNoiseTest i k l m f g)

/-- Any finite family of matrix-white-noise evaluations has a joint Gaussian law. -/
theorem isGaussianProcess_matrixNoiseValue {d : ℕ} {T : Type*}
    (i k : T → Fin d) (f : T → GaussianSpatialL2 d) :
    IsGaussianProcess (fun t => matrixNoiseValue (i t) (k t) (f t))
      (noiseLaw (GaussianNoiseIndex d)) :=
  (isGaussianProcess_isonormalValue (gaussianNoiseBasis d)).comp_right
    (fun t => matrixNoiseTest (i t) (k t) (f t))

end SpontaneousStochasticity.Gaussian
