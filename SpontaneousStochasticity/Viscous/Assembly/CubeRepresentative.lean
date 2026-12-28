module

public import SpontaneousStochasticity.Viscous.Exist.Representative
public import Mathlib.Topology.ContinuousMap.Compact
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitTimePDEIdentification
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PartDomainTransport
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Joint measurability of continuous representatives for variable loads -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization
open MeasureTheory Set ZeroTraceSobolev
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)}

/-- Evaluate a continuous map from the closed domain on the open domain,
and assign zero on its complement. -/
@[expose] def viscousCubeRepExtend (v : C(closure Q, ℝ)) : Vec d → ℝ := by
  classical
  exact fun x => if hx : x ∈ Q then v ⟨x, subset_closure hx⟩ else 0

private theorem viscousCubeRepExtend_measurable (hQ : IsOpen Q) (v : C(closure Q, ℝ)) :
    Measurable (viscousCubeRepExtend v) := by
  refine measurable_of_restrict_of_restrict_compl hQ.measurableSet ?_ ?_
  · have heq : Q.domRestrict (viscousCubeRepExtend v) =
        fun x : Q => v ⟨x, subset_closure x.2⟩ :=
      funext fun x => dite_eq_left x.2
    rw [heq]
    exact v.continuous.measurable.comp
      ((measurable_subtype_coe (p := fun x => x ∈ Q)).subtype_mk)
  · have heq : (Qᶜ).domRestrict (viscousCubeRepExtend v) =
        fun _ : ↑(Qᶜ) => (0 : ℝ) :=
      funext fun x => dite_eq_right x.2
    rw [heq]
    exact measurable_const

private theorem viscousCubeRepExtend_memLp (hQ : IsOpenBoundedConvexDomain Q)
    [CompactSpace (closure Q)] (v : C(closure Q, ℝ)) :
    MemLp (viscousCubeRepExtend v) 2 (volumeMeasureOn Q) := by
  have := hQ.isFiniteMeasure_restrict_volume
  apply MemLp.of_bound (viscousCubeRepExtend_measurable hQ.isOpen v).aestronglyMeasurable ‖v‖
  filter_upwards [ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hx
  unfold viscousCubeRepExtend
  rw [dite_eq_left hx]
  exact v.norm_coe_le_norm _

/-- The (L^2) image of a continuous map on the closure, keeping its values
on the open domain. -/
def viscousCubeRepToL2 (hQ : IsOpenBoundedConvexDomain Q) [CompactSpace (closure Q)]
    (v : C(closure Q, ℝ)) : ScalarL2 Q :=
  (viscousCubeRepExtend_memLp hQ v).toLp _

theorem viscousCubeRepToL2_ae (hQ : IsOpenBoundedConvexDomain Q) [CompactSpace (closure Q)]
    (v : C(closure Q, ℝ)) :
    ∀ᵐ x ∂volumeMeasureOn Q, ∀ hx : x ∈ Q,
      viscousCubeRepToL2 hQ v x = v ⟨x, subset_closure hx⟩ := by
  filter_upwards [(viscousCubeRepExtend_memLp hQ v).coeFn_toLp] with x hx hmem
  exact hx.trans (dite_eq_left hmem)

private theorem continuous_viscousCubeRepToL2 (hQ : IsOpenBoundedConvexDomain Q)
    [CompactSpace (closure Q)] : Continuous (viscousCubeRepToL2 hQ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (scalarL2Factor Q).toNNReal) fun v w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (scalarL2Factor_nonneg Q)]
  apply norm_scalarL2_le_of_ae_bound hQ _ (norm_nonneg _)
  filter_upwards [Lp.coeFn_sub (viscousCubeRepToL2 hQ v) (viscousCubeRepToL2 hQ w),
    viscousCubeRepToL2_ae hQ v, viscousCubeRepToL2_ae hQ w,
    ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hsub hv hw hx
  rw [hsub, Pi.sub_apply, hv hx, hw hx, ← Real.norm_eq_abs]
  exact (v - w).norm_coe_le_norm ⟨x, subset_closure hx⟩

private theorem injective_viscousCubeRepToL2 (hQ : IsOpenBoundedConvexDomain Q)
    [CompactSpace (closure Q)] : Function.Injective (viscousCubeRepToL2 hQ) := by
  intro v w h
  have hae : viscousCubeRepExtend v =ᵐ[volumeMeasureOn Q] viscousCubeRepExtend w := by
    exact (viscousCubeRepExtend_memLp hQ v).coeFn_toLp.symm.trans
      ((congrArg (fun u : ScalarL2 Q => (u : Vec d → ℝ)) h).eventuallyEq.trans
        (viscousCubeRepExtend_memLp hQ w).coeFn_toLp)
  have hc (f : C(closure Q, ℝ)) : ContinuousOn (viscousCubeRepExtend f) Q := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : Q.domRestrict (viscousCubeRepExtend f) = fun x : Q => f ⟨x, subset_closure x.2⟩ :=
      funext fun x => dite_eq_left x.2
    rw [heq]
    exact f.continuous.comp (continuous_subtype_val.subtype_mk _)
  have heq := Measure.eqOn_open_of_ae_eq hae hQ.isOpen (hc v) (hc w)
  have hd : DenseRange (Set.inclusion (subset_closure : Q ⊆ closure Q)) :=
    (denseRange_inclusion_iff subset_closure).mpr (subset_refl _)
  apply ContinuousMap.coe_injective
  apply hd.equalizer v.continuous w.continuous
  funext x
  exact (dite_eq_left x.2).symm.trans ((heq x.2).trans (dite_eq_left x.2))

variable {S : Type*} [MeasurableSpace S]

/-- Recover a family of continuous representatives from its measurable
(L^2) classes, then evaluate jointly with the point in the domain. -/
theorem measurable_viscousCubeRep_eval (hQ : IsOpenBoundedConvexDomain Q)
    [CompactSpace (closure Q)] {v : S → C(closure Q, ℝ)}
    (hv : @Measurable _ _ inferInstance (borel (ScalarL2 Q)) (viscousCubeRepToL2 hQ ∘ v)) :
    Measurable (fun p : S × Vec d => viscousCubeRepExtend (v p.1) p.2) := by
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  have : BorelSpace (ScalarL2 Q) := ⟨rfl⟩
  have hclosed : IsClosed (closure Q) := isClosed_closure
  have : PolishSpace (closure Q) := hclosed.polishSpace
  have : PolishSpace C(closure Q, ℝ) := inferInstance
  have hvmeas := ((continuous_viscousCubeRepToL2 hQ).measurableEmbedding
    (injective_viscousCubeRepToL2 hQ)).measurable_comp_iff.mp hv
  let A := {p : S × Vec d | p.2 ∈ Q}
  have hmem : MeasurableSet A := measurable_snd hQ.isOpen.measurableSet
  refine measurable_of_restrict_of_restrict_compl hmem ?_ ?_
  · have heq : A.domRestrict (fun p : S × Vec d => viscousCubeRepExtend (v p.1) p.2) =
        fun p : A => v p.1.1 ⟨p.1.2, subset_closure p.2⟩ :=
      funext fun p => dite_eq_left p.2
    rw [heq]
    have hx : Measurable (fun p : A => (⟨p.1.2, subset_closure p.2⟩ : closure Q)) :=
      (measurable_snd.comp measurable_subtype_coe).subtype_mk
    exact (continuous_eval.measurable).comp
      (((hvmeas.comp measurable_fst).comp measurable_subtype_coe).prodMk hx)
  · have heq : (Aᶜ).domRestrict (fun p : S × Vec d => viscousCubeRepExtend (v p.1) p.2) =
        fun _ : ↑(Aᶜ) => (0 : ℝ) :=
      funext fun p => dite_eq_right p.2
    rw [heq]
    exact measurable_const

end

end SpontaneousStochasticity.Viscous
