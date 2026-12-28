module

public import SpontaneousStochasticity.CutoffRegularity.EnergyNorm
public import SpontaneousStochasticity.Holdercut.Approximation
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.CutoffRegularity.EquationData
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Trace.Density
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepDatumSplit

/-! # Passing the energy estimate to general traces and the infinite cutoff -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization MeasureTheory Filter Set
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.Gauge SpontaneousStochasticity.Viscous
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem cutoff_halfHolder_memVectorL2 {m : ℤ} {y : Vec d} {g : Vec d → Vec d}
    (hg : holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞) :
    MemVectorL2 (openCube y (3 ^ m)) g := by
  let Q := openCube y (3 ^ m)
  let K := Real.sqrt (Real.sqrt d) * (holdercutDataSeminorm Q g).toReal
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hhold := cutoff_halfHolder_of_euclidean hg
  have hQ := Trace.trace_openCube_domain y (3 ^ m)
  have hy : y ∈ Q := by
    change y ∈ openCube y (3 ^ m)
    rw [openCube_eq_supBall y (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hQ.isBoundedDomain.isBounded
  have hcont : ContinuousOn g Q := continuousOn_of_holderSeminormBoundOn hK hhold
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  refine MemLp.of_bound (hcont.aestronglyMeasurable hQ.isOpen.measurableSet)
    (‖g y‖ + K * D ^ (1 / 2 : ℝ)) ?_
  refine ae_restrict_of_forall_mem hQ.isOpen.measurableSet fun x hx => ?_
  have hxy : ‖x - y‖ ≤ D := by simpa only [dist_eq_norm] using hD hx hy
  calc
    ‖g x‖ ≤ ‖g x - g y‖ + ‖g y‖ := norm_le_norm_sub_add _ _
    _ ≤ K * ‖x - y‖ ^ (1 / 2 : ℝ) + ‖g y‖ := add_le_add (hhold x hx y hy) le_rfl
    _ ≤ K * D ^ (1 / 2 : ℝ) + ‖g y‖ := add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hxy (by norm_num)) hK) le_rfl
    _ = _ := add_comm _ _

/-- Step 7 passes to arbitrary traces and to the anchored infinite cutoff.
The finite estimates are used along the sequence of Appendix B. -/
theorem cutoff_energy_transfer [NeZero d] {gamma : ℝ}
    (hgamm : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (m : ℤ) (y : Vec d) (nu s alpha CE : ℝ) (hnu : 0 < nu)
    (X : ℕ) (sign : ℝ) :
    let Q := openCube y (3 ^ m)
    let b := fun (l : ℤ) x => sign • cutoff l (cutoffSampleOfOmegaReg hgamm.1 j) x
    let bInf := fun x => sign • anchoredStream hgamm j x
    ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
      (∀ l : ℤ, m ≤ l → ∀ (h u : H1Function Q), ContDiff ℝ (⊤ : ℕ∞) h.toFun →
        HasZeroTraceDifferenceOn Q u h →
        IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b l x) Q u g →
        ∀ x ∈ Q, (x ∈ openCube y (3 ^ (m - 1)) ∨ h.toFun = 0) →
          ∀ n : ℤ, n ≤ m - (X : ℤ) →
            let f := fun w => Real.sqrt (vecNormSq (u.grad w))
            Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
              CE * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                (Real.sqrt nu * normalizedL2On Q f +
                  (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal)) →
      ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) → ∀ u : H1Function Q,
        IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + (L.elim bInf b) x) Q u g →
        ∀ x ∈ Q, (x ∈ openCube y (3 ^ (m - 1)) ∨ ∃ w : H10Function Q, u = w.toH1Function) →
          ∀ n : ℤ, n ≤ m - (X : ℤ) →
            let f := fun w => Real.sqrt (vecNormSq (u.grad w))
            Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
              CE * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                (Real.sqrt nu * normalizedL2On Q f +
                  (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal) := by
  intro Q b bInf g hg hfin L hL u hu x hx hV n hn f
  let c := fun l => sign • finiteShellIncrement j.1 0 l 0
  have hc : ∀ l, matTranspose (c l) = -c l := by
    intro l
    exact (Matrix.transpose_smul sign _).trans (by rw [finiteShellIncrement_skew, smul_neg])
  have hcont (L : Option ℤ) : Continuous (L.elim bInf b) := by
    cases L with
    | none => exact (anchoredStream_continuous hgamm j).const_smul sign
    | some L =>
      exact (continuous_matrix fun i k =>
        continuous_cutoff_entry L (cutoffSampleOfOmegaReg hgamm.1 j) i k).const_smul sign
  have hskew (L : Option ℤ) (_x : Vec d) (_hx : _x ∈ Q) :
      matTranspose ((L.elim bInf b) _x) = -(L.elim bInf b) _x := by
    cases L with
    | none =>
      change (sign • anchoredStream hgamm j _x).transpose = -(sign • anchoredStream hgamm j _x)
      have hs : (anchoredStream hgamm j _x).transpose = -anchoredStream hgamm j _x :=
        anchoredStream_skew hgamm j _x
      rw [Matrix.transpose_smul, hs, smul_neg]
    | some l =>
      change (sign • cutoff l (cutoffSampleOfOmegaReg hgamm.1 j) _x).transpose =
        -(sign • cutoff l (cutoffSampleOfOmegaReg hgamm.1 j) _x)
      rw [Matrix.transpose_smul, cutoff_skew, smul_neg]
  have hQ := Trace.trace_openCube_domain y (3 ^ m)
  have hmeas (L : Option ℤ) (i k : Fin d) :
      Measurable (Q.indicator (fun x => (L.elim bInf b) x i k)) :=
    ((hcont L).matrix_elem i k).measurable.indicator hQ.isOpen.measurableSet
  have hbound (L : Option ℤ) : ∃ M : ℝ, ∀ x ∈ Q, ‖HilbertVec.applyMat ((L.elim bInf b) x)‖ ≤ M := by
    have hcomp := hQ.isBoundedDomain.isBounded.isCompact_closure
    have hnorm := (holdercut_applyMat_uniformContinuous.continuous.comp (hcont L)).norm
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hnorm.continuousOn
    refine ⟨M, fun x hx => ?_⟩
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hM x (subset_closure hx)
  have hlim := holdercut_anchored hgamm j sign hQ.isOpen.measurableSet hQ.isBoundedDomain.isBounded
  obtain ⟨l, h, v, hl, _, hsm, hz, ht, hw, _, hgrad⟩ := holdercut_approximation m y hnu b bInf c
    hmeas hskew hbound hc hlim L hL g (cutoff_halfHolder_memVectorL2 hg) u hu
  let W := truncatedOpenCube y x (3 ^ m) (3 ^ n)
  have hW : W ⊆ Q := inter_subset_right
  have htW := tendsto_cutoff_normalized_gradient hW hgrad
  have htQ := tendsto_cutoff_normalized_gradient (Subset.rfl : Q ⊆ Q) hgrad
  let Fg := (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal
  let K := CE * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n))
  exact le_of_tendsto_of_tendsto' (htW.const_mul (Real.sqrt nu))
    (((htQ.const_mul (Real.sqrt nu)).add_const Fg).const_mul K)
    (fun i => hfin (l i) (hl i) (h i) (v i) (hsm i) (ht i) (hw i) x hx
      (hV.imp_right (hz i)) n hn)

end SpontaneousStochasticity.CutoffRegularity
