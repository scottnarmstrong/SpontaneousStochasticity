module

public import SpontaneousStochasticity.BlockExpansion.Variation.Spatial
import SpontaneousStochasticity.Blocks.FieldSymmetry
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Measurability of the remainder and its local size -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open scoped Topology
open Algsuperdiff.Section3.Provider.Corrector

variable (b : Expansion hP)

theorem measurable_dw : Measurable (Function.uncurry b.dw) :=
  (measurable_gradient hP b.ν (b.m+b.h) b.adj b.e).sub
    (measurable_gradient hP b.ν b.m b.adj b.e)

theorem measurable_q (i : Fin d) : Measurable (fun ω => (b.q ω).toVec i) :=
  (measurable_pi_apply i).comp ((HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (Lp.stronglyMeasurable b.q).measurable)

theorem measurable_remainderGrad : Measurable (Function.uncurry b.remainderGrad) := by
  refine (measurable_dw b).sub (Finset.measurable_sum _ fun i _ => ?_)
  exact ((measurable_q b i).comp measurable_fst).smul
    (measurable_gradient hP b.ν b.m b.adj (basisVec i))

theorem continuous_remainder : ∀ᵐ ω ∂P.toMeasure, Continuous (b.remainder ω) := by
  filter_upwards [b.old.2.2, b.top.2.2, ae_all_iff.mpr (fun i => (b.axes i).2.2)] with ω hu hv ha
  exact (hv.1.sub hu.1).sub (continuous_finsetSum _ fun i _ => continuous_const.mul (ha i).1)

theorem measurable_remainder (x : Vec d) : Measurable fun ω => b.remainder ω x := by
  have hp : Measurable (fun ω : ShellSequence d => (ω, x)) := measurable_id.prodMk measurable_const
  exact ((b.top.1.comp hp).sub (b.old.1.comp hp)).sub
    (Finset.measurable_sum _ fun i _ => (measurable_q b i).mul ((b.axes i).1.comp hp))

private theorem measurable_entry (x : Vec d) (i j : Fin d) :
    Measurable fun ω => b.H ω x i j := by
  have hm := (measurable_pi_apply x).comp
    (Blocks.finiteShellIncrement_measurable_realization (d := d) (b.m+0) (b.m+b.h))
  exact measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm))

/-- Difference quotients give measurable evaluations of the classical
column divergence without choosing a derivative representative. -/
theorem measurable_divergence (x : Vec d) :
    Measurable fun ω => blockColumnDivergence (b.H ω) x := by
  refine measurable_pi_iff.mpr fun i => Finset.measurable_sum _ fun j _ => ?_
  let f := fun ω y => b.H ω y j i
  let G := fun t : ℝ => fun ω => t⁻¹ • (f ω (x + t • basisVec j) - f ω x)
  have hm (t : ℝ) : Measurable (G t) :=
    (measurable_const (a := t⁻¹)).smul
      ((measurable_entry b (x + t • basisVec j) j i).sub (measurable_entry b x j i))
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ)) hm (tendsto_pi_nhds.mpr ?_)
  intro ω
  have hd : Differentiable ℝ (f ω) :=
    (contDiff_pi.mp (contDiff_pi.mp (H_smooth b ω) j) i).differentiable (by norm_num)
  exact ((hd x).hasFDerivAt.hasLineDerivAt (basisVec j)).tendsto_slope_zero

theorem continuous_load : ∀ᵐ ω ∂P.toMeasure, Continuous (b.load b.v ω) := by
  filter_upwards [b.top.2.2] with ω hv
  have hc : Continuous (blockColumnDivergence (b.H ω)) := by
    refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    exact ((contDiff_pi.mp (contDiff_pi.mp (H_smooth b ω) j) i).continuous_fderiv
      (by norm_num)).clm_apply continuous_const
  exact (continuous_const.mul hv.1).smul hc

theorem measurable_load (x : Vec d) : Measurable fun ω => b.load b.v ω x :=
  (measurable_const.mul (b.top.1.comp (measurable_id.prodMk measurable_const))).smul
    (measurable_divergence b x)

theorem measurable_size (β : ℝ) :
    AEMeasurable (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) P.toMeasure := by
  have hu := measurable_holder (b.Q 3) (1-β) (measurable_remainder b) (continuous_remainder b)
  have hf := measurable_holder (P := P) (g := fun ω => HilbertVec.ofVec ∘ b.load b.v ω)
    (b.Q 3) (1-β) (fun x => (HilbertVec.ofVecL d).continuous.measurable.comp (measurable_load b x))
    ((continuous_load b).mono fun _ hc => (HilbertVec.ofVecL d).continuous.comp hc)
  exact (measurable_energy b.ν b.s _ (measurable_remainderGrad b)).aemeasurable.add
    ((aemeasurable_const.mul hu).add (aemeasurable_const.mul hf))

end SpontaneousStochasticity.BlockExpansion.Variation
