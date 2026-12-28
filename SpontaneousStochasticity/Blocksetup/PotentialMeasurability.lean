module

public import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
import Homogenization.Sobolev.Foundations.CubePoisson.Solver
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Compactness.Lindelof

/-! # Measurability of a local mean-zero potential -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Homogenization MeasureTheory
open scoped ENNReal

private theorem blocksetup_measurable_of_edist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (hf : ∀ z, Measurable (fun ω => edist (f ω) z)) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  let V := {zr : E × ℝ≥0∞ | Metric.eball zr.1 zr.2 ⊆ U}
  let B := fun p : V => Metric.eball p.1.1 p.1.2
  have hc : U ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := EMetric.isOpen_iff.mp hU x hx
    exact Set.mem_iUnion.mpr ⟨⟨(x, r), hsub⟩, Metric.mem_eball_self hr⟩
  obtain ⟨J, hJ, hcov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover B
    (fun _ => Metric.isOpen_eball) hc
  have he : U = ⋃ j ∈ J, B j :=
    Set.Subset.antisymm hcov (Set.iUnion₂_subset fun j _ => j.2)
  rw [he, Set.preimage_iUnion]
  simp_rw [Set.preimage_iUnion]
  exact MeasurableSet.biUnion hJ fun j _ => measurableSet_lt (hf j.1.1) measurable_const

private theorem blocksetup_measurable_eLpNorm_slice {Ω X E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {η : Measure X} [SFinite η] {g : Ω → X → E}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω => eLpNorm (g ω) 2 η) := by
  have hm : Measurable (fun ω => ∫⁻ x, ‖g ω x‖ₑ ^ (2 : ℝ) ∂η) :=
    ((hg.enorm).pow_const (2 : ℝ)).lintegral_prod_right
  have hf (ω) : eLpNorm (g ω) 2 η = (∫⁻ x, ‖g ω x‖ₑ ^ (2 : ℝ) ∂η) ^ (1 / 2 : ℝ) := by
    have H : AEStronglyMeasurable (g ω) η :=
      (hg.comp (measurable_prodMk_left : Measurable (Prod.mk ω : X → Ω × X))).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) H]
    norm_num
  simp_rw [hf]
  exact hm.pow_const _

private theorem blocksetup_measurable_l2_slice {Ω X E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {η : Measure X} [IsFiniteMeasure η] {g : Ω → X → E}
    (hg : Measurable (Function.uncurry g)) :
    ∃ G : Ω → Lp E 2 η, @Measurable _ _ _ (borel _) G ∧
      ∀ ω (hω : MemLp (g ω) 2 η), G ω = hω.toLp (g ω) := by
  classical
  let : MeasurableSpace (Lp E 2 η) := borel (Lp E 2 η)
  let : BorelSpace (Lp E 2 η) := ⟨rfl⟩
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace E := inferInstance
  let G (ω : Ω) : Lp E 2 η := if hω : MemLp (g ω) 2 η then hω.toLp (g ω) else 0
  refine ⟨G, blocksetup_measurable_of_edist ?_, fun ω hω => dite_eq_left hω⟩
  intro v
  have hgs : MeasurableSet {ω | MemLp (g ω) 2 η} :=
    measurableSet_lt (blocksetup_measurable_eLpNorm_slice hg) measurable_const
  have hdiff : Measurable (fun ω => eLpNorm (g ω - (v : X → E)) 2 η) :=
    blocksetup_measurable_eLpNorm_slice (hg.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
  have he (ω : Ω) : edist (G ω) v =
      (if MemLp (g ω) 2 η then eLpNorm (g ω - (v : X → E)) 2 η else edist 0 v) := by
    by_cases h : MemLp (g ω) 2 η
    · dsimp only [G]
      rw [dite_eq_left h, ite_eq_left h]
      have hv : (Lp.memLp v).toLp (v : X → E) = v := Lp.toLp_coeFn v (Lp.memLp v)
      exact (congrArg (edist (h.toLp (g ω))) hv.symm).trans (Lp.edist_toLp_toLp _ _ _ _)
    · dsimp only [G]
      rw [dite_eq_right h, ite_eq_right h]
  simp_rw [he]
  exact hdiff.ite hgs measurable_const

private noncomputable def blocksetup_potential_solver {d : ℕ} {U : Set (Vec d)} (hC : H1CoerciveEstimate U)
    [IsFiniteMeasure (volumeMeasureOn U)]
    (G : HilbertVectorL2 U) :
    H1CoerciveHilbertSpace (U := U) :=
  let e := (H1CoerciveHilbert.isCoercive_gradientBilin (U := U) hC).continuousLinearEquivOfBilin
  e.symm (H1CoerciveHilbert.forcingRieszMap (U := U)
    ((InnerProductSpace.toDual ℝ (HilbertVectorL2 U) G).comp
      (H1CoerciveHilbert.gradientCLM (U := U))))

private theorem blocksetup_potential_solver_continuous {d : ℕ} {U : Set (Vec d)} (hC : H1CoerciveEstimate U)
    [IsFiniteMeasure (volumeMeasureOn U)] :
    Continuous (blocksetup_potential_solver hC) := by
  unfold blocksetup_potential_solver H1CoerciveHilbert.forcingRieszMap
  dsimp only
  exact Continuous.comp (by fun_prop : Continuous
    (H1CoerciveHilbert.isCoercive_gradientBilin
      hC).continuousLinearEquivOfBilin.symm)
    ((InnerProductSpace.toDual ℝ (H1CoerciveHilbertSpace (U := U))).symm.continuous.comp
      ((InnerProductSpace.toDual ℝ (HilbertVectorL2 U)).continuous.clm_comp_const
        (H1CoerciveHilbert.gradientCLM (U := U))))

private theorem blocksetup_potential_solver_recovers {d : ℕ} {U : Set (Vec d)} (hC : H1CoerciveEstimate U)
    [IsFiniteMeasure (volumeMeasureOn U)] (w : H1MeanZeroFunction U) :
    blocksetup_potential_solver hC w.gradToHilbertVectorL2 = w.toH1CoerciveHilbertSpace := by
  unfold blocksetup_potential_solver
  dsimp only
  rw [ContinuousLinearEquiv.symm_apply_eq]
  apply ext_inner_right ℝ
  intro z
  rw [H1CoerciveHilbert.inner_forcingRieszMap_apply, IsCoercive.continuousLinearEquivOfBilin_apply,
    H1CoerciveHilbert.gradientBilin_apply,
    H1MeanZeroFunction.H1CoerciveHilbert_gradient_toH1CoerciveHilbertSpace]
  rfl

/-- Recover mean-zero local potentials from a jointly measurable gradient. On
samples with an H¹ potential the recovered weak gradient equals that gradient.
The scalar L² classes of the recovered potentials are measurable. -/
theorem exists_blocksetup_measurable_potential {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U)
    {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Vec d → Vec d}
    (hg : Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x)))) :
    ∃ u : Ω → H1Function U,
      @Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2) ∧
      ∀ ω (w : H1Function U),
        w.grad =ᵐ[volumeMeasureOn U] g ω →
        (u ω).grad =ᵐ[volumeMeasureOn U] g ω := by
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    hU.isFiniteMeasure_restrict_volume
  let hC := h1CoerciveEstimate_of_isOpenBoundedConvexDomain hU
  obtain ⟨G, hG, hGe⟩ := blocksetup_measurable_l2_slice (η := volumeMeasureOn U) hg
  let W := fun ω => blocksetup_potential_solver hC (G ω)
  let u := fun ω => (H1CoerciveHilbert.toH1MeanZeroFunction (W ω)).toH1Function
  have hvalue : (fun ω => (u ω).toScalarL2) =
      fun ω => H1CoerciveHilbert.valueCLM (W ω) :=
    funext fun ω => H1CoerciveHilbert.toH1MeanZeroFunction_toScalarL2 (W ω)
  refine ⟨u, ?_, ?_⟩
  · rw [hvalue]
    let : MeasurableSpace (HilbertVectorL2 U) := borel (HilbertVectorL2 U)
    let : BorelSpace (HilbertVectorL2 U) := ⟨rfl⟩
    let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
    let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
    exact ((H1CoerciveHilbert.valueCLM (U := U)).continuous.comp
      (blocksetup_potential_solver_continuous hC)).measurable.comp hG
  · intro ω w hw
    have hwae := hw.fun_comp HilbertVec.ofVec
    have hmem : MemLp (fun x => HilbertVec.ofVec (g ω x)) 2 (volumeMeasureOn U) :=
      (memLp_congr_ae (w.coeFn_gradToHilbertVectorL2.trans hwae)).mp
        (Lp.memLp w.gradToHilbertVectorL2)
    have hGω : G ω = w.toMeanZero.gradToHilbertVectorL2 := by
      rw [hGe ω hmem]
      apply Lp.ext
      exact hmem.coeFn_toLp.trans
        ((w.toMeanZero.toH1Function.coeFn_gradToHilbertVectorL2).trans
          (by
            filter_upwards [hwae] with x hx
            simpa only [hilbertifyVecField, H1Function.toMeanZero_grad, Function.comp_apply] using hx)).symm
    have hW : W ω = w.toMeanZero.toH1CoerciveHilbertSpace := by
      dsimp only [W]
      rw [hGω, blocksetup_potential_solver_recovers]
    have he : (u ω).gradToHilbertVectorL2 = w.toMeanZero.gradToHilbertVectorL2 := by
      change (H1CoerciveHilbert.toH1MeanZeroFunction (W ω)).gradToHilbertVectorL2 = _
      rw [H1CoerciveHilbert.toH1MeanZeroFunction_gradToHilbertVectorL2, hW,
        H1MeanZeroFunction.H1CoerciveHilbert_gradient_toH1CoerciveHilbertSpace]
    have h₂ : (⇑w.toMeanZero.gradToHilbertVectorL2) =ᵐ[volumeMeasureOn U]
        hilbertifyVecField w.toMeanZero.toH1Function.grad :=
      w.toMeanZero.toH1Function.coeFn_gradToHilbertVectorL2
    have h₁ := (u ω).coeFn_gradToHilbertVectorL2.symm.trans (he.symm ▸ h₂)
    filter_upwards [h₁, hw] with x hx hx'
    have hgrad := congrArg HilbertVec.toVec hx
    simpa only [hilbertifyVecField, HilbertVec.toVec_ofVec, H1Function.toMeanZero_grad, hx'] using hgrad

end SpontaneousStochasticity.Blocksetup
