module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.BlockExpansion.Smoothed.Equation
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Perturb.SmoothLoad
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Order.IsLUB

/-! # Measurability of the load and the local solution size -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Pairing Interfaces.Blocksetup Algsuperdiff.Section5.Support
open scoped Matrix.Norms.Elementwise

private theorem holder_measurable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (U : Set (Vec d)) (α : ℝ) (f : ShellSequence d → Vec d → E)
    (hf : ∀ x, Measurable (fun ω => f ω x)) (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (f ω)) :
    AEMeasurable (fun ω => pairingHolderSeminormOn U α (f ω)) P.toMeasure := by
  let T := {p : Vec d × Vec d // p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2}
  let x (p : T) := p.val.1
  let y (p : T) := p.val.2
  let F (ω : ShellSequence d) (p : T) :=
    ENNReal.ofReal (‖f ω (x p) - f ω (y p)‖ / euclideanDist (x p) (y p) ^ α)
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense T
  let : Countable S := hS.to_subtype
  have hm : Measurable (fun ω => ⨆ p : S, F ω p.1) :=
    Measurable.iSup fun p => (((hf _).sub (hf _)).norm.div_const _).ennreal_ofReal
  apply hm.aemeasurable.congr
  filter_upwards [hc] with ω ho
  have hx : Continuous x := continuous_fst.comp continuous_subtype_val
  have hy : Continuous y := continuous_snd.comp continuous_subtype_val
  have hdpos (p : T) : 0 < euclideanDist (x p) (y p) := by
    rw [euclideanDist_eq_norm_sub_ofVec]
    apply norm_pos_iff.mpr
    exact fun h => p.property.2.2 ((HilbertVec.continuousLinearEquivVec d).symm.injective
      (sub_eq_zero.mp h))
  have hdcont : Continuous (fun p => euclideanDist (x p) (y p)) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.ofVecL d).continuous.comp hx).sub
      ((HilbertVec.ofVecL d).continuous.comp hy)).norm
  have hF : Continuous (F ω) := by
    exact ENNReal.continuous_ofReal.comp ((((ho.comp hx).sub (ho.comp hy)).norm).div
      (hdcont.rpow_const (fun p => Or.inl (hdpos p).ne'))
      (fun p => (Real.rpow_pos_of_pos (hdpos p) α).ne'))
  rw [hd.ciSup' hF]
  unfold pairingHolderSeminormOn
  apply le_antisymm
  · exact iSup_le fun p => le_iSup_of_le (x p) (le_iSup_of_le p.property.1
      (le_iSup_of_le (y p) (le_iSup_of_le p.property.2.1 (le_iSup_of_le p.property.2.2 le_rfl))))
  · exact iSup_le fun a => iSup_le fun ha => iSup_le fun b => iSup_le fun hb =>
      iSup_le fun hab => le_iSup (F ω) ⟨(a,b),ha,hb,hab⟩

theorem spatial_measurable (g : ShellSequence d → Vec d → HilbertVec d)
    (hg : Measurable (Function.uncurry g)) (j : ℤ) :
    Measurable (fun ω => spatialL2 (cube 0 j) (g ω)) := by
  let μ := FractionalNecas.necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ j)
  let : IsProbabilityMeasure μ := normalized_prob 0 j
  have he (ω : ShellSequence d) : spatialL2 (cube 0 j) (g ω) =
      (∫⁻ x, ‖g ω x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have hm : Measurable (g ω) := hg.comp (measurable_const.prodMk measurable_id)
    rw [spatialL2, normalized_measure, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num) (by norm_num) hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [he]
  exact ((hg.enorm.pow_const (2 : ℝ)).lintegral_prod_right' (ν := μ)).pow_const _

variable {hP : ShellLaw d γ cstar P} (b : Expansion hP)

private theorem div_measurable (x : Vec d) :
    Measurable (fun ω => blockColumnDivergence (b.H ω) x) := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun ω => ∑ i, fderiv ℝ (fun y => b.H ω y i j) x (basisVec i))
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  let f (ω : ShellSequence d) : C(Vec d, ℝ) :=
    ⟨fun y => b.H ω y i j, (continuous_apply j).comp
      ((continuous_apply i).comp (increment_smooth b ω).continuous)⟩
  have hf : Measurable f := by
    apply ContinuousMap.measurable_iff_eval.2
    intro y
    have hm := (measurable_pi_apply y).comp
      (Blocks.finiteShellIncrement_measurable_realization (d := d) (b.m + 0) (b.m + b.h))
    exact measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm))
  exact (measurable_fderiv_apply_const_with_param ℝ
    (f := fun z : C(Vec d, ℝ) => fun y => z y) continuous_eval (basisVec i)).comp
      (hf.prodMk (measurable_const (a := x)))

theorem load_cont : ∀ᵐ ω ∂P.toMeasure, Continuous (b.load b.v ω) := by
  filter_upwards [b.top.2.2] with ω hv
  have hH : ContDiff ℝ 1 (b.H ω) := (increment_smooth b ω).of_le (by norm_num)
  have hc : Continuous (blockColumnDivergence (b.H ω)) :=
    continuous_pi fun j => continuous_matFieldDiv_apply (k := b.H ω)
      (fun i j => contDiff_pi.mp (contDiff_pi.mp hH i) j) j
  exact (continuous_const.mul hv.1).smul hc

theorem load_measurable (β : ℝ) (j : ℤ) :
    AEMeasurable (fun ω => loadSize b.m β b.s (b.Q j) (b.load b.v ω)) P.toMeasure := by
  have hm (x : Vec d) : Measurable (fun ω => (HilbertVec.ofVec ∘ b.load b.v ω) x) := by
    have hv : Measurable (fun ω => b.v ω x) := b.top.1.comp
      (measurable_id.prodMk (measurable_const (a := x)))
    exact (HilbertVec.ofVecL d).continuous.measurable.comp
      ((hv.const_mul (orientation b.adj * b.s)).smul (div_measurable b x))
  exact aemeasurable_const.mul (holder_measurable (b.Q j) (1-β) _ hm
    ((load_cont b).mono fun _ hc => (HilbertVec.ofVecL d).continuous.comp hc))

theorem w_cont : ∀ᵐ ω ∂P.toMeasure, Continuous (b.w ω) := by
  filter_upwards [b.top.2.2, b.old.2.2] with ω hv hu
  exact hv.1.sub hu.1

theorem size_measurable (β : ℝ) (j : ℤ) :
    AEStronglyMeasurable (b.Y β j b.w b.dw (b.load b.v)) P.toMeasure := by
  have hw (x : Vec d) : Measurable (fun ω => b.w ω x) :=
    (b.top.1.sub b.old.1).comp (measurable_id.prodMk (measurable_const (a := x)))
  have hg (r : ℤ) : Measurable (Function.uncurry (fun ω =>
      HilbertVec.ofVec ∘ gradient hP b.ν r b.adj b.e ω)) :=
    measurable_shellRealization ((measurable_const (a := HilbertVec.ofVec b.e)).add
      (Lp.stronglyMeasurable (correction hP b.ν r b.adj b.e)).measurable)
  have hm := spatial_measurable (fun ω => HilbertVec.ofVec ∘ b.dw ω)
    ((hg (b.m+b.h)).sub (hg b.m)) (b.m+j)
  exact ((aemeasurable_const.mul hm.aemeasurable).add
    ((aemeasurable_const.mul (holder_measurable (b.Q j) (1-β) b.w hw (w_cont b))).add
      (load_measurable b β j))).aestronglyMeasurable

end SpontaneousStochasticity.BlockExpansion.Smoothed
