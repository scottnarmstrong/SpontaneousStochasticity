module

public import SpontaneousStochasticity.Defect.ResidueClasses
import Mathlib.Probability.Moments.Variance

/-! # Variance of the average in the fixed-cutoff residue coloring -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization MeasureTheory ProbabilityTheory

private theorem finiteCutoff_centeredColor_sum_variance {Ω ι β : Type*}
    [MeasurableSpace Ω] [DecidableEq β] [Fintype β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (T : Finset ι) (color : ι → β)
    (X : ι → Ω → ℝ) (hLp : ∀ i ∈ T, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ T, ∫ ω, X i ω ∂μ = 0)
    (hindep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → color i = color j → IndepFun (X i) (X j) μ) :
    Integrable (fun ω => (∑ i ∈ T, X i ω) ^ 2) μ ∧
      (∫ ω, (∑ i ∈ T, X i ω) ^ 2 ∂μ) ≤
        (Fintype.card β : ℝ) * ∑ i ∈ T, ∫ ω, X i ω ^ 2 ∂μ := by
  classical
  let Tᵦ (b : β) := T.filter (fun i => color i = b)
  let Y (b : β) (ω : Ω) := ∑ i ∈ Tᵦ b, X i ω
  have hYLp (b : β) : MemLp (Y b) 2 μ := by
    have he : Y b = ∑ i ∈ Tᵦ b, X i := by
      funext ω
      rw [Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum' (Tᵦ b) (fun i hi => hLp i (Finset.mem_filter.mp hi).1)
  have hYint (b : β) : Integrable (fun ω => Y b ω ^ 2) μ := (hYLp b).integrable_sq
  have hmeanY (b : β) : ∫ ω, Y b ω ∂μ = 0 := by
    unfold Y
    rw [integral_finsetSum _ (fun i hi => (hLp i (Finset.mem_filter.mp hi).1).integrable (by norm_num))]
    exact Finset.sum_eq_zero (fun i hi => hmean i (Finset.mem_filter.mp hi).1)
  have hYi (b : β) :
      (∫ ω, Y b ω ^ 2 ∂μ) = ∑ i ∈ Tᵦ b, ∫ ω, X i ω ^ 2 ∂μ := by
    rw [← variance_of_integral_eq_zero (hYLp b).aemeasurable (hmeanY b)]
    unfold Y
    simp_rw [← Finset.sum_apply]
    rw [IndepFun.variance_sum (fun i hi => hLp i (Finset.mem_filter.mp hi).1)]
    · exact Finset.sum_congr rfl fun i hi =>
        variance_of_integral_eq_zero (hLp i (Finset.mem_filter.mp hi).1).aemeasurable
          (hmean i (Finset.mem_filter.mp hi).1)
    · intro i hi j hj hij
      rcases Finset.mem_filter.mp hi with ⟨hiT, hic⟩
      rcases Finset.mem_filter.mp hj with ⟨hjT, hjc⟩
      exact hindep i hiT j hjT hij (hic.trans hjc.symm)
  have hsum (f : ι → ℝ) : ∑ b : β, ∑ i ∈ Tᵦ b, f i = ∑ i ∈ T, f i :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hSq : Integrable (fun ω => (∑ i ∈ T, X i ω) ^ 2) μ := by
    simpa only [Finset.sum_apply] using (memLp_finsetSum' T hLp).integrable_sq
  refine ⟨hSq, ?_⟩
  have hCS (ω : Ω) : (∑ i ∈ T, X i ω) ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ b : β, Y b ω ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : β => (1 : ℝ)) (fun b => Y b ω)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Y, hsum] using h
  have hbounded := integral_mono hSq ((integrable_finsetSum _ (fun b _ => hYint b)).const_mul _) hCS
  rw [integral_const_mul, integral_finsetSum _ (fun b _ => hYint b)] at hbounded
  simpa only [hYi, hsum] using hbounded

/-- Finite-range variance bound for the centered tile sum. In particular,
dividing by the squared tile count gives the variance of the average. -/
theorem finiteCutoff_centered_tile_sum_sq {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {r t : ℤ}
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r)) (hrt : r ≤ t)
    (T : Finset (TriadicCube d)) (hT : ∀ R ∈ T, R.scale = t)
    (X : TriadicCube d → ShellSequence d → ℝ)
    (hlocal : ∀ R ∈ T, ∃ Y : ShellSequence d → ℝ,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
      X R =ᵐ[P.toMeasure] Y)
    (hLp : ∀ R ∈ T, MemLp (X R) 2 P.toMeasure) :
    let f := fun ω => (∑ R ∈ T, (X R ω - ∫ w, X R w ∂P.toMeasure)) ^ 2
    Integrable f P.toMeasure ∧
      (∫ ω, f ω ∂P.toMeasure) ≤
        ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d * ∑ R ∈ T, ∫ ω, X R ω ^ 2 ∂P.toMeasure := by
  classical
  let Z (R : TriadicCube d) (ω : ShellSequence d) := X R ω - ∫ w, X R w ∂P.toMeasure
  have hZ (R : TriadicCube d) (hR : R ∈ T) : MemLp (Z R) 2 P.toMeasure :=
    (hLp R hR).sub (memLp_const _)
  have hmean (R : TriadicCube d) (hR : R ∈ T) : ∫ ω, Z R ω ∂P.toMeasure = 0 := by
    have h := (hLp R hR).integrable (by norm_num)
    show ∫ ω, X R ω - (∫ w, X R w ∂P.toMeasure) ∂P.toMeasure = 0
    rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hi (R : TriadicCube d) (hR : R ∈ T) (S : TriadicCube d) (hS : S ∈ T) (hne : R ≠ S)
      (hc : finiteCutoffColor R = finiteCutoffColor S) : IndepFun (Z R) (Z S) P.toMeasure := by
    obtain ⟨XR, hXR, hXRae⟩ := hlocal R hR
    obtain ⟨XS, hXS, hXSae⟩ := hlocal S hS
    have hind := hκ.2.2.2.2.2.2.2 _ _ (measurableSet_cubeSet R) (measurableSet_cubeSet S)
      (fun _ hx _ hy => finiteCutoff_color_separated hrt (hT R hR) (hT S hS) hne hc hx hy)
    let YR (ω : ShellSequence d) := XR ω - ∫ w, X R w ∂P.toMeasure
    let YS (ω : ShellSequence d) := XS ω - ∫ w, X S w ∂P.toMeasure
    have hYR : @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ YR :=
      hXR.sub measurable_const
    have hYS : @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet S)) _ YS :=
      hXS.sub measurable_const
    have hind' : IndepFun YR YS P.toMeasure := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hYR.comap_le) hYS.comap_le
    exact hind'.congr (hXRae.symm.fun_sub Filter.EventuallyEq.rfl)
      (hXSae.symm.fun_sub Filter.EventuallyEq.rfl)
  have h := finiteCutoff_centeredColor_sum_variance T finiteCutoffColor Z hZ hmean hi
  refine ⟨h.1, h.2.trans ?_⟩
  have hcard : (Fintype.card (FiniteCutoffColor d) : ℝ) =
      ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d := by
    simp [FiniteCutoffColor]
  rw [hcard]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro R hR
  rw [← variance_of_integral_eq_zero (hZ R hR).aemeasurable (hmean R hR)]
  have he : variance (Z R) P.toMeasure = variance (X R) P.toMeasure :=
    variance_sub_const (hLp R hR).aestronglyMeasurable _
  rw [he]
  exact variance_le_expectation_sq (hLp R hR).aestronglyMeasurable

end SpontaneousStochasticity.Defect
