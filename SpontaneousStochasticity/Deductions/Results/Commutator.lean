module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The critical commutator -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open MeasureTheory FourierTransform

/-- The positive-order Bessel multiplication estimate. -/
theorem positiveBesselMultiplier {d : ℕ} : Commutator.Positive (d := d) :=
  fun ht hb h' => Endpoint.exists_positive_bessel_multiplier
    («E» := EuclideanSpace ℝ (Fin d)) ht hb h'

/-- The negative-order Bessel multiplication estimate. -/
theorem negativeBesselMultiplier {d : ℕ} : Commutator.Negative (d := d) :=
  fun ht hb h' => Endpoint.exists_negative_bessel_multiplier
    («E» := EuclideanSpace ℝ (Fin d)) ht hb h'

/-- Plancherel's norm identity. -/
theorem plancherel : type_of% (@Lp.norm_fourier_eq) := @Lp.norm_fourier_eq

/-- Lemma 10.8: harmonic summability and quantitative Fourier bound. -/
theorem commutator (d : ℕ) : commutatorStmt d :=
  Commutator.commutator_of_inputs (d := d) positiveBesselMultiplier negativeBesselMultiplier plancherel

/-- Lemma 10.8 specialized to the dyadic smoothing used in the domain proof. -/
theorem endpointCommutator : type_of% (@Commutator.exists_endpoint_commutator_sum) :=
  @Commutator.exists_endpoint_commutator_sum

end SpontaneousStochasticity.Deductions.Results
