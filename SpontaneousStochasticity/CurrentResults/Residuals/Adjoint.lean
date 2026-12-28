module

public import SpontaneousStochasticity.CurrentResults.Residuals.Solution
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Twoform.Coupled

/-! # Testing the reversed equation against the divergence-load solution -/

public section

namespace SpontaneousStochasticity.CurrentResults.Residuals

open DivergenceFormProcess.Form Homogenization TopologicalSpace
open ZeroTraceSobolev Resolvent Twoform Yaglom Smoothrate

variable {d : ℕ} {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
variable (lam ν : PosReal)

private theorem transpose_pairing {Q : Opens (Vec d)}
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (P Z : HilbertVectorL2 (Q : Set (Vec d))) :
    coefficientPairing (fun x => ν.1 • (1 : Mat d) - anchoredStream hg k x)
      (Q : Set (Vec d)) P Z =
    coefficientPairing (fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x)
      (Q : Set (Vec d)) Z P := by
  have hp := twoform_coefficient_pairing hg k hQ ν.1 1 Z P
  have hm := twoform_coefficient_pairing hg k hQ ν.1 (-1) P Z
  simp only [one_smul, one_mul] at hp
  simp only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [hp, hm, twoform_stream_skew hg k hQ P Z, sub_neg_eq_add, real_inner_comm P Z]

private theorem diagonal_pairing {Q : Opens (Vec d)}
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (P : HilbertVectorL2 (Q : Set (Vec d))) :
    coefficientPairing (fun x => ν.1 • (1 : Mat d) - anchoredStream hg k x)
      (Q : Set (Vec d)) P P = ν.1 * ‖P‖ ^ 2 := by
  have hm := twoform_coefficient_pairing hg k hQ ν.1 (-1) P P
  simp only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [hm, real_inner_self_eq_norm_sq]
  linarith only [twoform_stream_skew hg k hQ P P]

variable [NeZero d] (M : ℕ+)

local notation "U" => (triadicCube d M : Set (Vec d))
local notation "H" => ScalarL2 U
local notation "rM" => ((3 : ℝ) ^ M.val)
local notation "hCube" => (killed_openCube_domain (0 : Vec d) rM)
local notation "T" => (residualOperator (Q := triadicCube d M) hg k hCube lam ν)

/-- Lemma 10.4(ii). Reversing the stream gives the adjoint scalar solution,
whose negative scaled gradient is the adjoint of the residual operator. -/
theorem adjoint_eq (h : H) :
    let R : H →L[ℝ] H := smoothrateViscousOperator hg k 0 rM ν lam
    let y : ZeroTraceSobolev U := killedResolvent hg (Gauge.negateOmegaReg k) 0 rM ν.2 lam.2.le h
    toL2 y = R.adjoint h ∧ (T).adjoint h = (-Real.sqrt ν.1) • gradient y := by
  intro R y
  constructor
  · apply ext_inner_right ℝ
    intro f
    have hr : R f = toL2 (killedResolvent hg k 0 rM ν.2 lam.2.le f) :=
      smoothrateViscousOperator_apply hg k 0 rM ν lam f
    rw [ContinuousLinearMap.adjoint_inner_left, hr]
    exact (twoform_viscous_adjoint_pairing hg k 0 rM ν lam f h).symm
  · apply ext_inner_right ℝ
    intro b
    obtain ⟨z, hz, hw⟩ := residualOperator_weak (Q := triadicCube d M) hg k hCube lam ν b
    have hy : lam.1 * inner ℝ (toL2 y) (toL2 z) +
        coefficientPairing (fun x => ν.1 • (1 : Mat d) - anchoredStream hg k x)
          U (gradient y) (gradient z) = inner ℝ h (toL2 z) :=
      killedResolvent_negate_weak hg k 0 rM ν.2 lam.2.le h z
    rw [ContinuousLinearMap.adjoint_inner_left, ← hz, ← hy,
      transpose_pairing (Q := triadicCube d M) hg k ν hCube,
      real_inner_comm (toL2 z) (toL2 y), real_inner_smul_left, real_inner_comm b (gradient y)]
    exact hw y

/-- Testing the reversed equation on its own solution gives the squared
norm of the adjoint as a quadratic form in the scalar resolvent. -/
theorem adjoint_norm_sq (h : H) :
    let R : H →L[ℝ] H := smoothrateViscousOperator hg k 0 rM ν lam
    ‖(T).adjoint h‖ ^ 2 = inner ℝ h (R.adjoint h) - lam.1 * ‖R.adjoint h‖ ^ 2 := by
  intro R
  let y : ZeroTraceSobolev U := killedResolvent hg (Gauge.negateOmegaReg k) 0 rM ν.2 lam.2.le h
  have hy : lam.1 * inner ℝ (toL2 y) (toL2 y) +
      coefficientPairing (fun x => ν.1 • (1 : Mat d) - anchoredStream hg k x)
        U (gradient y) (gradient y) = inner ℝ h (toL2 y) :=
    killedResolvent_negate_weak hg k 0 rM ν.2 lam.2.le h y
  rw [diagonal_pairing (Q := triadicCube d M) hg k ν hCube, real_inner_self_eq_norm_sq] at hy
  have ha : toL2 y = R.adjoint h ∧ (T).adjoint h = (-Real.sqrt ν.1) • gradient y :=
    adjoint_eq hg k lam ν M h
  rw [ha.2, ← ha.1, norm_smul, mul_pow, norm_neg, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt ν.2.le, ← hy, add_sub_cancel_left]

end SpontaneousStochasticity.CurrentResults.Residuals
