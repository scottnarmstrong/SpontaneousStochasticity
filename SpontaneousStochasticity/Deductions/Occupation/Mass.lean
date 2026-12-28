module

public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
public import SpontaneousStochasticity.Pairing.ClosedMapL2
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Strongrate.ResolventLoad
public import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint
import SpontaneousStochasticity.Resolvent.Killed.Representative
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The discounted mass estimate in Proposition 2.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open Homogenization MeasureTheory Resolvent Set Pairing Smoothrate Strongrate UniformRates Filter
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) {r : ℝ} (hr : 0 < r) (ν : Ioi (0 : ℝ))

local notation "Q" => openCube (0 : Vec d) r
local notation "m" => volume.restrict Q
local notation "a" => (Subtype.mk (1 : ℝ) zero_lt_one : Ioi (0 : ℝ))

/-- The unit-discount solution takes values in the unit interval almost everywhere. -/
theorem viscous_interval (f : UnitLoad Q) (hf : ∀ᵐ x ∂m, 0 ≤ f.1.1 x) :
    ∀ᵐ x ∂m, toL2 (killedResolvent hg j 0 r ν.2 zero_le_one f.1.1) x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨u, he, hu, hb, _⟩ := strongrate_resolvent_residual hg j 0 r ν a f.1
  have hp := killedWeak_nonneg (killed_openCube_domain 0 r) ν.2 zero_le_one
    (Eventually.of_forall (killed_anchoredStream_skew hg j)) u hu hf
  have h₁ := ENNReal.toReal_mono ENNReal.one_ne_top f.2
  rw [ENNReal.toReal_one] at h₁
  rw [← he, toL2_ofH10Function]
  filter_upwards [u.toH1Function.coeFn_toScalarL2, hb, hp] with x hx h hpos
  rw [hx]
  exact ⟨hpos, (le_abs_self _).trans (h.trans (by simpa using h₁))⟩

/-- The continuous representative satisfies the same bound up to the boundary. -/
theorem viscous_bound (f : UnitLoad Q) (x : closure Q) :
    |killedResolventRep hd hg j 0 hr ν.2 zero_le_one f.1.1 f.1.2 x| ≤ 1 := by
  let v := killedResolventRep hd hg j 0 hr ν.2 zero_le_one f.1.1 f.1.2
  have hQ := killed_openCube_domain (0 : Vec d) r
  have hc := (continuousOn_pairingClosedMapExtension v).abs
  have he : (fun y => min |pairingClosedMapExtension v y| 1) =ᵐ[m]
      (fun y => |pairingClosedMapExtension v y|) := by
    have ha := ((killedResolventRep_spec hd hg j 0 hr ν.2 zero_le_one f.1.1 f.1.2 v).mpr rfl).2
    filter_upwards [ha, ae_restrict_mem hQ.isOpen.measurableSet,
      strongrate_resolvent_abs_le hg j 0 r ν a f.1] with y hy hyQ hb
    apply min_eq_left
    rw [pairingClosedMapExtension, dite_eq_left (subset_closure hyQ), ← hy (subset_closure hyQ)]
    exact hb.trans (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top f.2)
  have hm := hc.inf' (continuousOn_const (c := (1 : ℝ)))
  have heQ := Measure.eqOn_open_of_ae_eq he hQ.isOpen (hm.mono subset_closure) (hc.mono subset_closure)
  have hx := min_eq_left_iff.mp (heQ.of_subset_closure hm hc subset_closure Subset.rfl x.2)
  simpa only [pairingClosedMapExtension, dite_eq_left x.2] using hx

variable [IsFiniteMeasure (volume.restrict (openCube (0 : Vec d) r))]
  [CompactSpace (closure (openCube (0 : Vec d) r))]

/-- The L² realization agrees with the continuous representative. -/
theorem viscous_class (f : KilledBoundedLoad Q) :
    pairingClosedMapToL2 (killed_openCube_domain 0 r).isOpen.measurableSet
      (killedResolventRep hd hg j 0 hr ν.2 zero_le_one f.1 f.2) =
      smoothrateViscousOperator hg j 0 r ν a f.1 := by
  rw [smoothrateViscousOperator_apply]
  apply Lp.ext
  refine (coeFn_pairingClosedMapToL2 _ _).trans ?_
  filter_upwards [((killedResolventRep_spec hd hg j 0 hr ν.2 zero_le_one f.1 f.2 _).mpr rfl).2,
    ae_restrict_mem (killed_openCube_domain (0 : Vec d) r).isOpen.measurableSet] with x hx hxQ
  rw [pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  exact (hx _).symm

/-- Positivity and the adjoint acting on one bound squared mass by the volume of the load. -/
theorem viscous_mass (f : UnitLoad Q) (hf : ∀ᵐ x ∂m, 0 ≤ f.1.1 x)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hs : U ⊆ Q)
    (hz : ∀ᵐ x ∂m, x ∉ U → f.1.1 x = 0) :
    ‖pairingClosedMapToL2 (killed_openCube_domain 0 r).isOpen.measurableSet
      (killedResolventRep hd hg j 0 hr ν.2 zero_le_one f.1.1 f.1.2)‖ ^ 2 ≤
        (volume U).toReal := by
  let g : KilledBoundedLoad Q := ⟨Lp.const 2 m (1 : ℝ),
    (memLp_const (1 : ℝ)).ae_eq (Lp.coeFn_const _ _ _).symm⟩
  have hg1 : ∀ᵐ x ∂m, g.1 x = 1 := Lp.coeFn_const _ _ _
  have hg2 : eLpNorm g.1 ∞ m ≤ 1 := by
    simpa using eLpNorm_le_of_ae_bound (p := ∞) g.2.aestronglyMeasurable
      (hg1.mono fun _ hx => (congrArg norm hx).le.trans (norm_one.le))
  let R := smoothrateViscousOperator hg j 0 r ν a
  let S := smoothrateViscousOperator hg (killedNegateSample j) 0 r ν a
  have hu : ∀ᵐ x ∂m, R f.1.1 x ∈ Icc (0 : ℝ) 1 := by
    unfold R
    rw [smoothrateViscousOperator_apply]
    exact viscous_interval hg j ν f hf
  have hv : ∀ᵐ x ∂m, S g.1 x ∈ Icc (0 : ℝ) 1 := by
    unfold S
    rw [smoothrateViscousOperator_apply]
    exact viscous_interval hg _ ν ⟨g, hg2⟩ (hg1.mono fun _ hx => hx.ge.trans' zero_le_one)
  have hid : inner ℝ (R f.1.1) g.1 = inner ℝ f.1.1 (S g.1) := by
    have H := R.adjoint_inner_right f.1.1 g.1
    unfold R at H
    rw [adjoint_smoothrateViscousOperator] at H
    exact H.symm
  rw [viscous_class, ← real_inner_self_eq_norm_sq]
  change inner ℝ (R f.1.1) (R f.1.1) ≤ _
  calc
    _ ≤ inner ℝ (R f.1.1) g.1 := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_mono_ae (L2.integrable_inner ..) (L2.integrable_inner ..)
      filter_upwards [hu, hg1] with x hx hgx
      simp only [Real.inner_apply, hgx, mul_one]
      exact mul_le_of_le_one_left hx.1 hx.2
    _ = _ := hid
    _ ≤ ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂m := by
      rw [L2.inner_def]
      apply integral_mono_ae (L2.integrable_inner ..) ((integrable_const _).indicator hU)
      filter_upwards [hv, hz, ae_le_eLpNormEssSup (f := f.1.1) (μ := m)] with x hx hy hb
      rw [Real.inner_apply]
      by_cases h : x ∈ U
      · rw [indicator_of_mem h]
        rw [← eLpNorm_exponent_top f.1.2.aestronglyMeasurable] at hb
        have hle : ‖f.1.1 x‖ ≤ 1 := by
          rw [← ENNReal.ofReal_le_one, ofReal_norm]
          exact hb.trans f.2
        exact (mul_le_of_le_one_left hx.1 ((le_abs_self _).trans hle)).trans hx.2
      · rw [indicator_of_notMem h, hy h, zero_mul]
    _ = _ := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.restrict_apply hU, inter_eq_left.mpr hs]

end SpontaneousStochasticity.Deductions.Occupation
