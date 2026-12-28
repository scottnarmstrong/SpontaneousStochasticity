module

public import SpontaneousStochasticity.Brown.Path
import Mathlib.MeasureTheory.Group.Convolution

/-!
# The product heat transition kernel

At time `t` the independent coordinate variances are `2σt`.
Chapman–Kolmogorov follows from Gaussian convolution in each coordinate.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

variable {d : ℕ}

private noncomputable def standardBrownianVector (d : ℕ) : Measure (Vec d) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

private instance standardBrownianVector_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (standardBrownianVector d) := by
  unfold standardBrownianVector
  infer_instance

private noncomputable def brownianHeatKernelJoint (d : ℕ) (sigma : Set.Ioi (0 : ℝ)) :
    Kernel (NNReal × Vec d) (Vec d) :=
  (Kernel.id ×ₖ Kernel.const (NNReal × Vec d) (standardBrownianVector d)).map
    (fun p : (NNReal × Vec d) × Vec d =>
      p.1.2 + Real.sqrt (brownianVarianceRate sigma * p.1.1 : NNReal) • p.2)

private theorem brownianHeatKernelJoint_apply_map (sigma : Set.Ioi (0 : ℝ))
    (p : NNReal × Vec d) :
    brownianHeatKernelJoint d sigma p =
      (standardBrownianVector d).map
        (fun z : Vec d => p.2 + Real.sqrt (brownianVarianceRate sigma * p.1 : NNReal) • z) := by
  have hm : Measurable (fun q : (NNReal × Vec d) × Vec d =>
      q.1.2 + Real.sqrt (brownianVarianceRate sigma * q.1.1 : NNReal) • q.2) := by
    fun_prop
  rw [brownianHeatKernelJoint, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm (by fun_prop)]
  rfl

private theorem brownianHeatKernelJoint_apply (sigma : Set.Ioi (0 : ℝ)) (p : NNReal × Vec d) :
    brownianHeatKernelJoint d sigma p =
      Measure.pi (fun i => gaussianReal (p.2 i) (brownianVarianceRate sigma * p.1)) := by
  let a := brownianVarianceRate sigma * p.1
  rw [brownianHeatKernelJoint_apply_map]
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
    (fun w i => p.2 i + Real.sqrt a * w i) = _
  have h (i : Fin d) : Measurable (fun w : ℝ => p.2 i + Real.sqrt a * w) := by fun_prop
  have (i : Fin d) : IsProbabilityMeasure ((gaussianReal 0 1).map
      (fun w : ℝ => p.2 i + Real.sqrt a * w)) :=
    (Measure.isProbabilityMeasure_map_iff (h i).aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun i => (h i).aemeasurable)]
  simp_rw [← gaussianReal_eq_map_add_sqrt_mul]
  rfl

private theorem brownian_gaussianVector_add (x : Vec d) (s t : NNReal) :
    ((Measure.pi (fun i => gaussianReal (x i) s)).prod
      (Measure.pi (fun _ : Fin d => gaussianReal 0 t))).map
      (fun p : Vec d × Vec d => p.1 + p.2) =
        Measure.pi (fun i => gaussianReal (x i) (s + t)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun i => gaussianReal (x i) s) (fun _ => gaussianReal 0 t)).map_eq
  change (Measure.map _ ((Measure.pi (fun i => gaussianReal (x i) s)).prod
    (Measure.pi (fun _ : Fin d => gaussianReal 0 t)))) = _
  have hmPlus : Measurable (fun p : Vec d × Vec d => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  rw [← he, Measure.map_map hmPlus e.measurable]
  change ((Measure.pi fun i => (gaussianReal (x i) s).prod (gaussianReal 0 t))).map
    (fun (p : Fin d → ℝ × ℝ) i => (p i).1 + (p i).2) = _
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have (i : Fin d) : IsProbabilityMeasure
      (((gaussianReal (x i) s).prod (gaussianReal 0 t)).map
        (fun p : ℝ × ℝ => p.1 + p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun _ => hm.aemeasurable)]
  congr 1
  funext i
  apply Measure.ext_of_lintegral
  intro f hf
  have hmF : Measurable (fun p : ℝ × ℝ => f (p.1 + p.2)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_prod _ hmF.aemeasurable, ← Measure.lintegral_conv hf,
    gaussianReal_conv_gaussianReal, add_zero]

private theorem brownian_gaussianVector_translate (x : Vec d) (t : NNReal) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 t)).map (fun w : Vec d => x + w) =
      Measure.pi (fun i => gaussianReal (x i) t) := by
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 t)).map (fun w i => x i + w i) = _
  have hm (i : Fin d) : Measurable (fun w : ℝ => x i + w) := measurable_const.add measurable_id
  have (i : Fin d) : IsProbabilityMeasure
      ((gaussianReal 0 t).map (fun w : ℝ => x i + w)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  simp_rw [← gaussianReal_eq_map_const_add]

private noncomputable def brownianHeatKernel (d : ℕ) (sigma : Set.Ioi (0 : ℝ))
    (t : NNReal) : Kernel (Vec d) (Vec d) :=
  (brownianHeatKernelJoint d sigma).comap (fun x => (t, x))
    (measurable_const.prodMk measurable_id)

private theorem brownianHeatKernel_apply (sigma : Set.Ioi (0 : ℝ)) (t : NNReal) (x : Vec d) :
    brownianHeatKernel d sigma t x =
      Measure.pi (fun i => gaussianReal (x i) (brownianVarianceRate sigma * t)) :=
  brownianHeatKernelJoint_apply sigma (t, x)

/-- The heat transition semigroup of diffusivity `σ` on `Vec d`. -/
noncomputable def brownianHeatSemigroup (d : ℕ) (sigma : Set.Ioi (0 : ℝ)) :
    SubMarkovKernelSemigroup (Vec d) where
  kernel := brownianHeatKernel d sigma
  measurable_kernel := (brownianHeatKernelJoint d sigma).measurable
  kernel_zero := by
    apply Kernel.ext
    intro x
    rw [brownianHeatKernel_apply, mul_zero, Kernel.id_apply]
    simp_rw [gaussianReal_zero_var]
    apply Measure.pi_eq (fun s hs => ?_)
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    classical
    by_cases h : ∀ i, x i ∈ s i
    · simp [Set.mem_pi, h, Measure.dirac_apply', hs]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ _)]
      · simp [Set.mem_pi, h]
      · simp [Measure.dirac_apply' _ (hs i), hi]
  kernel_add := by
    intro s t
    apply Kernel.ext
    intro x
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hInner (y : Vec d) : ∫⁻ z, f z ∂brownianHeatKernel d sigma t y =
        ∫⁻ w, f (y + w) ∂Measure.pi (fun _ : Fin d =>
          gaussianReal 0 (brownianVarianceRate sigma * t)) := by
      have hm : Measurable (fun w : Vec d => y + w) := measurable_const.add measurable_id
      rw [brownianHeatKernel_apply, ← brownian_gaussianVector_translate, lintegral_map hf hm]
    rw [Kernel.lintegral_comp _ _ _ hf]
    simp_rw [hInner, brownianHeatKernel_apply]
    have hm : Measurable (fun p : Vec d × Vec d => p.1 + p.2) :=
      measurable_fst.add measurable_snd
    rw [mul_add, ← brownian_gaussianVector_add, lintegral_map hf hm]
    exact lintegral_prod _ (hf.comp hm).aemeasurable
  isSubMarkovKernel := by
    intro t x
    rw [brownianHeatKernel_apply, measure_univ]

/-- At each time and start the kernel is the product of the Gaussian marginals. -/
theorem brownianHeatSemigroup_apply (sigma : Set.Ioi (0 : ℝ)) (t : NNReal) (x : Vec d) :
    brownianHeatSemigroup d sigma t x =
      Measure.pi (fun i => gaussianReal (x i) (brownianVarianceRate sigma * t)) :=
  brownianHeatKernel_apply sigma t x

/-- The transition measures can be realized using a fixed standard Gaussian vector. -/
theorem brownianHeatSemigroup_apply_map (sigma : Set.Ioi (0 : ℝ)) (t : NNReal) (x : Vec d) :
    brownianHeatSemigroup d sigma t x =
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
        (fun z : Vec d => x + Real.sqrt (brownianVarianceRate sigma * t : NNReal) • z) :=
  brownianHeatKernelJoint_apply_map sigma (t, x)

theorem brownianHeatSemigroup_isConservative (sigma : Set.Ioi (0 : ℝ)) :
    (brownianHeatSemigroup d sigma).IsConservative := by
  intro t x
  rw [brownianHeatSemigroup_apply, measure_univ]

end SpontaneousStochasticity.Brown
