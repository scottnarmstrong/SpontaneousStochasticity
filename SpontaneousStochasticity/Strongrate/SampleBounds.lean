module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import SpontaneousStochasticity.Pairing.Basic
public import Mathlib.Algebra.BigOperators.Fin
import SpontaneousStochasticity.Strongrate.ResolventLoad
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Sample bounds for resolvents and bounded multipliers -/

public section

namespace SpontaneousStochasticity.Strongrate

open Homogenization MeasureTheory Filter Resolvent
open DivergenceFormProcess.Form ZeroTraceSobolev
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

/-- Bounded loads satisfy their essential-supremum bound almost everywhere. -/
private theorem strongrate_load_abs_le {d : ℕ} {Q : Set (Vec d)} (f : KilledBoundedLoad Q) :
    ∀ᵐ x ∂volume.restrict Q, |f.1 x| ≤ (eLpNorm f.1 ∞ (volume.restrict Q)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f.1) (μ := volume.restrict Q)] with x hx
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono f.2.eLpNorm_ne_top
    (by rwa [eLpNorm_exponent_top f.2.aestronglyMeasurable])

/-- An almost-everywhere bound for a bounded function controls its real
essential supremum. -/
theorem strongrate_toReal_eLpNorm_top_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂P, |f x| ≤ M) :
    (eLpNorm f ∞ P).toReal ≤ M := by
  have hb' : eLpNorm f ∞ P ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hf]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact hb.mono fun x hx => by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal hx
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb').trans_eq (ENNReal.toReal_ofReal hM)

/-- Bounded multiplication on the scalar Hilbert carrier. -/
theorem strongrate_multiplier_norm_le {d : ℕ} {Q : Set (Vec d)}
    (f : KilledBoundedLoad Q) (g : ScalarL2 Q) :
    ‖killedLoadMultiplier f g‖ ≤ (eLpNorm f.1 ∞ (volume.restrict Q)).toReal * ‖g‖ := by
  let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
  have hpt : ∀ᵐ x ∂volume.restrict Q, ‖killedLoadMultiplier f g x‖ ≤ A * ‖g x‖ := by
    filter_upwards [killedLoadMultiplier_ae f g, strongrate_load_abs_le f] with x hx hf
    rw [hx, norm_mul, Real.norm_eq_abs (f.1 x)]
    exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable
    (killedLoadMultiplier f g)) hpt (2 : ENNReal)
  rw [Lp.norm_def, Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) he).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg])

/-- The product load inherits the product of the two essential suprema. -/
theorem strongrate_load_product_bound {d : ℕ} {Q : Set (Vec d)} (f g : KilledBoundedLoad Q) :
    (eLpNorm (killedLoadProduct f g).1 ∞ (volume.restrict Q)).toReal ≤
      (eLpNorm f.1 ∞ (volume.restrict Q)).toReal * (eLpNorm g.1 ∞ (volume.restrict Q)).toReal := by
  apply strongrate_toReal_eLpNorm_top_le (killedLoadProduct f g).2.aestronglyMeasurable (by positivity)
  filter_upwards [killedLoadMultiplier_ae f g.1, strongrate_load_abs_le f, strongrate_load_abs_le g]
    with x hx hfx hgx
  change |killedLoadMultiplier f g.1 x| ≤ _
  rw [hx, abs_mul]
  exact mul_le_mul hfx hgx (abs_nonneg _) ENNReal.toReal_nonneg

/-- The linear resolvent on the regular sample agrees with the weak class,
and contracts scalar `L²` by the inverse discount. -/
theorem strongrate_exists_resolvent_operator {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ)) :
    let Q := openCube z r
    ∃ R : ScalarL2 Q →L[ℝ] ScalarL2 Q, ‖R‖ ≤ (lam : ℝ)⁻¹ ∧
      ∀ f, R f = toL2 (killedResolvent hg j z r nu.property lam.property.le f) := by
  intro Q
  let hQ := killed_openCube_domain z r
  have hs := killed_anchoredStream_skew hg j
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property hs
    (killed_anchoredStream_continuous hg j).continuousOn
  refine ⟨killedResolventL2 hQ nu.property lam.property.le hEll,
    killedResolventL2_opNorm hQ nu.property lam.property (Eventually.of_forall hs) hEll, ?_⟩
  intro f
  apply congrArg toL2
  exact ((killedResolventLinear_weak_iff hQ nu.property lam.property.le hEll f _).1
    ((killedResolvent_weak_iff hg j z r nu.property lam.property.le f _).2 rfl)).symm

/-- The two sample-specific resolvents satisfy the same maximum principle
on the selected regular sample. -/
theorem strongrate_resolvent_abs_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r)) :
    let Q := openCube z r
    ∀ᵐ x ∂volume.restrict Q,
      |toL2 (killedResolvent hg j z r nu.property lam.property.le f.1) x| ≤
        (lam : ℝ)⁻¹ * (eLpNorm f.1 ∞ (volume.restrict Q)).toReal := by
  intro Q
  obtain ⟨u, hclass, _, hs, _, _⟩ := strongrate_resolvent_residual hg j z r nu lam f
  rw [← hclass, toL2_ofH10Function]
  filter_upwards [u.toH1Function.coeFn_toScalarL2, hs] with x hx h
  rwa [hx]

/-- On a regular sample, the continuous representative has the pointwise
Hölder bound whenever its extended seminorm is bounded. -/
theorem strongrate_rep_holder {d : ℕ} {Q : Set (Vec d)} (v : C(closure Q, ℝ))
    {A : ℝ} (hA : 0 ≤ A)
    (h : Pairing.pairingHolderSeminormOn (closure Q) (1 / 2)
      (Pairing.pairingClosedMapExtension v) ≤ ENNReal.ofReal A) :
    ∀ x ∈ closure Q, ∀ y ∈ closure Q,
      |Pairing.pairingClosedMapExtension v x - Pairing.pairingClosedMapExtension v y| ≤
        A * euclideanDist x y ^ (1 / 2 : ℝ) := by
  intro x hx y hy
  by_cases he : x = y
  · rw [he, sub_self, abs_zero]
    exact mul_nonneg hA (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have hd : 0 < euclideanDist x y := by
    rw [euclideanDist]
    exact lt_of_le_of_ne (euclideanNorm_nonneg _) (Ne.symm (fun hz =>
      he (sub_eq_zero.mp (euclideanNorm_eq_zero_iff.mp hz))))
  let w := Pairing.pairingClosedMapExtension v
  have hle : ENNReal.ofReal (‖w x - w y‖ / euclideanDist x y ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal A := by
    refine le_trans ?_ h
    unfold Pairing.pairingHolderSeminormOn
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
      (le_iSup_of_le he le_rfl))))
  rw [ENNReal.ofReal_le_ofReal_iff hA, Real.norm_eq_abs] at hle
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp hle

end SpontaneousStochasticity.Strongrate
