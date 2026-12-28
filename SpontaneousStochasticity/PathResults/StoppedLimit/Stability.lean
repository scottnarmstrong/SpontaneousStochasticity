module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.PathResults.StoppedLimit.Process
import SpontaneousStochasticity.PathResults.StoppedLimit.Sampling
import SpontaneousStochasticity.PathResults.StoppedLimit.Mapping
import SpontaneousStochasticity.PathResults.StoppedLimit.Past
import SpontaneousStochasticity.Exitcont.Continuity
import SpontaneousStochasticity.Stopped.Terminal
import SpontaneousStochasticity.Trace.Extension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Stability of the stopped martingale under weak limits -/

public section

namespace SpontaneousStochasticity.PathResults.StoppedLimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

open ContinuousPath

private theorem left_good_neBot {G : Set ℝ} (hG : ∀ᵐ r ∂volume.restrict (Ioi 0), r ∈ G)
    {R : ℝ} (hR : 0 < R) : (𝓝[Iio R ∩ G] R).NeBot := by
  apply nhdsWithin_neBot.mpr
  intro t ht
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  let J := Ioo (max a 0) R
  have hJ : J ⊆ Ioi (0 : ℝ) := fun r hr => (le_max_right a 0).trans_lt hr.1
  have hμ : volume.restrict J ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hab.1 hR))).ne'
  let : NeBot (ae (volume.restrict J)) := ae_neBot.mpr hμ
  have hgood := hG.filter_mono (ae_mono (Measure.restrict_mono hJ le_rfl))
  obtain ⟨r, hr, hg⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and hgood).exists
  exact ⟨r, hs ⟨(le_max_left a 0).trans_lt hr.1, hr.2.trans hab.2⟩, hr.2, hg⟩

variable {Q : Opens (Vec d)} {a : ℝ} {u f : C(Vec d, ℝ)}
  {ν : ℕ → PathLaw d} {μ : PathLaw d} {v : ℕ → C(Vec d, ℝ)} {b c : ℝ}

private theorem inner_eq (hν : Tendsto ν atTop (𝓝 μ))
    (ha : 0 < a) (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    (hv : ∀ n y, ‖v n y‖ ≤ b) (hvlim : TendstoUniformly (fun n => ⇑(v n)) (⇑u) atTop)
    (hm : ∀ n, Martingale (stoppedPotentialProcess Q a (v n) f) canonicalFiltration (ν n).toMeasure)
    {R : Opens (Vec d)} (hle : ∀ w : Path, exitTime R w ≤ exitTime Q w)
    (he : ∀ᵐ w ∂μ.toMeasure, ContinuousAt (exitTime (R : Set (Vec d))) w)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Path} (hA : MeasurableSet[canonicalFiltration s] A)
    (hnull : μ.toMeasure (frontier A) = 0) :
    (∫ w in A, stoppedPotentialProcess R a u f t w ∂μ.toMeasure) =
      ∫ w in A, stoppedPotentialProcess R a u f s w ∂μ.toMeasure := by
  have H := tendsto_test_integral hν he ha hu hf hv hvlim (canonicalFiltration.le s _ hA) hnull
  exact tendsto_nhds_unique ((H t).congr fun n => sample_inner ha (hv n) hf (hm n) hle hst hA) (H s)

/-- Let the inner sides approach the side of the given cube from below.
Left continuity holds on every path, including paths of infinite lifetime. -/
private theorem outer_eq (hν : Tendsto ν atTop (𝓝 μ))
    (ha : 0 < a) (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    (hv : ∀ n y, ‖v n y‖ ≤ b) (hvlim : TendstoUniformly (fun n => ⇑(v n)) (⇑u) atTop)
    (hm : ∀ n, Martingale (stoppedPotentialProcess Q a (v n) f) canonicalFiltration (ν n).toMeasure)
    {z : Vec d} {r : ℝ} (hr : 0 < r) (hQ : (Q : Set (Vec d)) = openCube z r)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Path) (hA : MeasurableSet[canonicalFiltration s] A)
    (hnull : μ.toMeasure (frontier A) = 0) :
    (∫ w in A, stoppedPotentialProcess Q a u f t w ∂μ.toMeasure) =
      ∫ w in A, stoppedPotentialProcess Q a u f s w ∂μ.toMeasure := by
  let R (l : ℝ) : Opens (Vec d) := ⟨openCube z l, Trace.isOpen_trace_openCube z l⟩
  let G := {l : ℝ | ∀ᵐ w ∂μ.toMeasure, ContinuousAt (exitTime (openCube z l)) w}
  have hg : ∀ᵐ l ∂volume.restrict (Ioi 0), l ∈ G := by
    filter_upwards [Exitcont.ae_continuousAt_cube_exitTime_and_stop μ z] with l hl
    exact hl.mono fun _ hw => hw.1
  let L := 𝓝[Iio r ∩ G] r
  have : NeBot L := left_good_neBot hg hr
  have hlim (q : ℝ≥0) : Tendsto
      (fun l => ∫ w in A, stoppedPotentialProcess (R l) a u f q w ∂μ.toMeasure) L
      (𝓝 (∫ w in A, stoppedPotentialProcess Q a u f q w ∂μ.toMeasure)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun l => (process_measurable (R l) a u f q).aestronglyMeasurable)
      ⟨_, Eventually.of_forall fun l => ae_of_all _ (process_bound (R l) ha hu hf q)⟩
      (ae_of_all _ fun w => ?_)
    apply process_tendsto (R := R) (p := fun _ => w) tendsto_const_nhds tendsto_const_nhds
    rw [hQ]
    exact (Exitcont.continuousWithinAt_cube_exitTime_left z w r).tendsto.mono_left
      (nhdsWithin_mono _ inter_subset_left)
  refine tendsto_nhds_unique ((hlim t).congr' ?_) (hlim s)
  filter_upwards [show ∀ᶠ l in L, l ∈ Iio r ∩ G from self_mem_nhdsWithin] with l hl
  refine inner_eq hν ha hu hf hv hvlim hm (R := R l) ?_ hl.2 hst hA hnull
  intro w
  rw [hQ]
  exact Exitcont.monotone_cube_exitTime z w (le_of_lt hl.1)

/-- Lemma 7.5, Step 2. Uniform convergence of the potentials and weak
convergence of the laws preserve the canonical stopped martingale. -/
theorem martingale_limit (hν : Tendsto ν atTop (𝓝 μ))
    (hQ : ∃ (z : Vec d) (r : ℝ), 0 < r ∧ (Q : Set (Vec d)) = openCube z r)
    (ha : 0 < a) (hzero : ∀ y ∉ Q, u y = 0)
    (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    (hv : ∀ n y, ‖v n y‖ ≤ b) (hvlim : TendstoUniformly (fun n => ⇑(v n)) (⇑u) atTop)
    (hm : ∀ n, Martingale (stoppedPotentialProcess Q a (v n) f) canonicalFiltration (ν n).toMeasure) :
    Martingale (stoppedPotentialProcess Q a u f) canonicalFiltration μ.toMeasure := by
  obtain ⟨z, r, hr, hQ⟩ := hQ
  have had := Stopped.stoppedPotentialProcess_adapted (lam := a) (f := f) hzero
  have hi (q : ℝ≥0) := process_integrable Q ha hu hf q μ
  refine ⟨had, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (canonicalFiltration.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable
  intro A hA _
  exact (past_integral_eq (hi t) (hi s)
    (outer_eq hν ha hu hf hv hvlim hm hr hQ hst) A hA).symm

end

end SpontaneousStochasticity.PathResults.StoppedLimit
