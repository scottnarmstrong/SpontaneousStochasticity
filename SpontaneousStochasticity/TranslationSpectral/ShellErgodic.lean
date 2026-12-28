module

public import SpontaneousStochasticity.TranslationSpectral.Action
import SpontaneousStochasticity.TranslationSpectral.CylinderMixing
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # The translation-invariant subspace for the shell law

Exact decorrelation of separated cylinders identifies the matrix elements of
the mean ergodic projection. Cylinder density identifies the operator with
averaging over the shell law.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem inner_shellLp_const (c : ℂ) (f : Lp ℂ 2 P.toMeasure) :
    ⟪Lp.const 2 P.toMeasure c, f⟫ = conj c * ∫ j, f j ∂P.toMeasure := by
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := c)] with j hj
  rw [RCLike.inner_apply', hj]
  rfl

private theorem integral_shellCylinder {s : Set (ShellSequence d)} (hs : MeasurableSet s) (c : ℂ) :
    (∫ j, indicatorConstLp 2 hs (measure_ne_top P.toMeasure _) c j ∂P.toMeasure) =
      (P.toMeasure.real s : ℂ) * c := by
  rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator hs, setIntegral_const,
    Complex.real_smul]

private noncomputable def shellMeanOperator (P : ProbabilityMeasure (ShellSequence d)) :
    Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure :=
  (Lp.constL 2 P.toMeasure ℂ).comp (innerSL ℂ (Lp.const 2 P.toMeasure (1 : ℂ)))

private theorem shellMeanOperator_apply (f : Lp ℂ 2 P.toMeasure) :
    shellMeanOperator P f = Lp.const 2 P.toMeasure (∫ j, f j ∂P.toMeasure) := by
  simp only [shellMeanOperator, ContinuousLinearMap.comp_apply, Lp.constL_apply,
    innerSL_apply_apply, inner_shellLp_const, map_one, one_mul]

private theorem inner_shellMeanOperator (f g : Lp ℂ 2 P.toMeasure) :
    ⟪f, shellMeanOperator P g⟫ =
      conj (∫ j, f j ∂P.toMeasure) * (∫ j, g j ∂P.toMeasure) := by
  rw [← inner_conj_symm, shellMeanOperator_apply, inner_shellLp_const, map_mul, Complex.conj_conj,
    mul_comm]

private theorem shellTranslation_ray_iterate (hP : ShellLaw d gamma cstar P)
    (n : ℕ) (g : Lp ℂ 2 P.toMeasure) :
    (shellTranslation hP (fun _ => 1 : Vec d))^[n] g =
      shellTranslation hP (n • (fun _ => 1 : Vec d)) g := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, zero_nsmul, shellTranslation_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul', shellTranslation_add]

private noncomputable def shellRay (hP : ShellLaw d gamma cstar P) :
    Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure :=
  (shellTranslation hP (fun _ => 1 : Vec d)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem norm_shellRay_le_one (hP : ShellLaw d gamma cstar P) : ‖shellRay hP‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖shellTranslation hP (fun _ => 1 : Vec d) f‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, one_mul]

private noncomputable def shellRayProjection (hP : ShellLaw d gamma cstar P) :
    Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure :=
  (((shellRay hP).eqLocus (1 : Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure)) :
    Submodule ℂ (Lp ℂ 2 P.toMeasure)).starProjection

private theorem inner_shellRayProjection_cylinders (hP : ShellLaw d gamma cstar P)
    (s t : Finset (ℤ × Vec d)) {B : Set (s → Mat d)} {D : Set (t → Mat d)}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (b c : ℂ) :
    ⟪indicatorConstLp 2 (measurable_shellFiniteEval s hB) (measure_ne_top P.toMeasure _) b,
      shellRayProjection hP
        (indicatorConstLp 2 (measurable_shellFiniteEval t hD) (measure_ne_top P.toMeasure _) c)⟫ =
    ⟪indicatorConstLp 2 (measurable_shellFiniteEval s hB) (measure_ne_top P.toMeasure _) b,
      shellMeanOperator P
        (indicatorConstLp 2 (measurable_shellFiniteEval t hD) (measure_ne_top P.toMeasure _) c)⟫ := by
  let f := indicatorConstLp 2 (measurable_shellFiniteEval s hB) (measure_ne_top P.toMeasure _) b
  let g := indicatorConstLp 2 (measurable_shellFiniteEval t hD) (measure_ne_top P.toMeasure _) c
  have he : ∀ᶠ n : ℕ in atTop,
      ⟪f, shellTranslation hP (n • (fun _ => 1 : Vec d)) g⟫ = ⟪f, shellMeanOperator P g⟫ := by
    filter_upwards [eventually_shellTranslation_cylinder_inner hP s t hB hD b c] with n hn
    rw [hn, inner_shellMeanOperator]
    simp only [f, g, integral_shellCylinder, map_mul, Complex.conj_ofReal]
    ring
  have hlim : Tendsto (fun n : ℕ => ⟪f, shellTranslation hP (n • (fun _ => 1 : Vec d)) g⟫)
      atTop (𝓝 ⟪f, shellMeanOperator P g⟫) := tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  have havg : Tendsto (fun n => birkhoffAverage ℂ (shellRay hP) id n g)
      atTop (𝓝 (shellRayProjection hP g)) := by
    have h := (shellRay hP).tendsto_birkhoffAverage_orthogonalProjection (norm_shellRay_le_one hP) g
    simpa only [shellRayProjection, Submodule.coe_orthogonalProjectionOnto_apply] using h
  have hpa := ((innerSL ℂ f).continuous.tendsto (shellRayProjection hP g)).comp havg
  apply tendsto_nhds_unique hpa
  convert hlim.cesaro_smul using 1
  funext n
  simp only [Function.comp_apply, innerSL_apply_apply, birkhoffAverage, birkhoffSum, id_eq,
    inner_smul_right, inner_sum, RCLike.real_smul_eq_coe_mul]
  have hn : (↑((n : ℝ)⁻¹) : ℂ) = (n : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  · exact hn.symm
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (inner ℂ f) (shellTranslation_ray_iterate hP i g)

private theorem shellRayProjection_eq_mean (hP : ShellLaw d gamma cstar P) :
    shellRayProjection hP = shellMeanOperator P := by
  let A := shellRayProjection hP - shellMeanOperator P
  have hc (t : Finset (ℤ × Vec d)) (D : Set (t → Mat d)) (hD : MeasurableSet D) (c : ℂ) :
      A (indicatorConstLp 2 (measurable_shellFiniteEval t hD) (measure_ne_top P.toMeasure _) c) = 0 := by
    let g := indicatorConstLp 2 (measurable_shellFiniteEval t hD) (measure_ne_top P.toMeasure _) c
    let L := innerSL ℂ (A g)
    have htop : (L : Lp ℂ 2 P.toMeasure →ₗ[ℂ] ℂ).ker = ⊤ := by
      apply shellL2_eq_top_of_cylinder_indicators P _ L.isClosed_ker
      intro s B hB b
      rw [LinearMap.mem_ker]
      let f := indicatorConstLp 2 (measurable_shellFiniteEval s hB) (measure_ne_top P.toMeasure _) b
      change ⟪A g, f⟫ = 0
      have he : ⟪f, A g⟫ = 0 := by
        change ⟪f, shellRayProjection hP g - shellMeanOperator P g⟫ = 0
        rw [inner_sub_right, sub_eq_zero]
        exact inner_shellRayProjection_cylinders hP s t hB hD b c
      rw [← inner_conj_symm, he, map_zero]
    have hz : L (A g) = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hz
  have htop : (A : Lp ℂ 2 P.toMeasure →ₗ[ℂ] Lp ℂ 2 P.toMeasure).ker = ⊤ :=
    shellL2_eq_top_of_cylinder_indicators P _ A.isClosed_ker fun t D hD c =>
      LinearMap.mem_ker.mpr (hc t D hD c)
  apply ContinuousLinearMap.ext
  intro f
  have hf : A f = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  exact sub_eq_zero.mp hf

/-- A shell vector fixed by translations equals its constant mean. -/
theorem shellTranslation_eq_mean_of_fixed (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) (hf : ∀ x, shellTranslation hP x f = f) :
    f = Lp.const 2 P.toMeasure (∫ j, f j ∂P.toMeasure) := by
  have he : f ∈ (shellRay hP).eqLocus (1 : Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure) :=
    hf (fun _ => 1)
  have hp : shellRayProjection hP f = f := Submodule.starProjection_eq_self_iff.mpr he
  rw [shellRayProjection_eq_mean, shellMeanOperator_apply] at hp
  exact hp.symm

end SpontaneousStochasticity.TranslationSpectral
