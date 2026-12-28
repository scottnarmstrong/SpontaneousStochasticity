module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Blocksetup.Gauges
import SpontaneousStochasticity.Blocksetup.CoarsePoincare
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import SpontaneousStochasticity.Grad.AffineRealization
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Tiling.CubeCoordinates
import Homogenization.Book.Ch02.Dilation
import Algsuperdiff.Section24.Sensitivity.Provider.LambdaUnconditional.CubeScaling

/-! # The weak equation and oscillation of a block potential -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Homogenization Homogenization.Book.Ch02 Filter MeasureTheory
open Interfaces.Blocksetup
open scoped Matrix.Norms.Elementwise

private theorem blocksetup_coefficient_elliptic {d : ℕ} {U : Set (Vec d)}
    (hdom : IsOpenBoundedConvexDomain U)
    (ν : {v : ℝ // 0 < v}) (k : Vec d → Mat d) (hk : Continuous k)
    (hskew : ∀ x, (k x).transpose = -k x) :
    ∃ B : ℝ, ν.1 ≤ B ∧ IsEllipticFieldOn ν.1 B U
      (fun x => ν.1 • (1 : Mat d) + k x) := by
  have hK := hdom.isBoundedDomain.isBounded.isCompact_closure
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hk.continuousOn
  let B := ((d : ℝ) * (d : ℝ) * (ν.1 + M) ^ 2 + ν.1 ^ 2) / ν.1
  have hB : ν.1 ≤ B := by
    apply (le_div_iff₀ ν.2).mpr
    change ν.1 * ν.1 ≤ _
    rw [← sq]
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sq_nonneg _))
  refine ⟨B, hB, ?_⟩
  refine ⟨?_, fun x hx => CoarseObservables.cutoff_ellipticMatrix ν.1 ν.2 M
    (k x) (hskew x) (hM x (subset_closure hx))⟩
  classical
  have hm := (continuous_const.add hk : Continuous (fun x => ν.1 • (1 : Mat d) + k x)).measurable
  have he : (fun x i j => if x ∈ U then (ν.1 • (1 : Mat d) + k x) i j else 0) =
      U.indicator (fun x => ν.1 • (1 : Mat d) + k x) := by
    funext x i j
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx, ite_eq_left hx]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx]
      rfl
  rw [he]
  exact hm.indicator hdom.isOpen.measurableSet

/-- On one full-measure event the stationary gradient admits potentials on
every translated cube. Every H¹ representative on such a cube is weakly harmonic. -/
theorem blocksetup_ae_harmonic_potential {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (hF : Grad.IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F) :
    ∀ᵐ ω ∂P.toMeasure, ∀ (z : Vec d) (j : ℤ),
      let Q := openCube z ((3 : ℝ) ^ j)
      let A : CoeffField d := fun x => ν.1 • (1 : Mat d) + κ ω x
      (∃ w : H1Function Q, Interfaces.Energy.isBlockPotentialOn e F ω w) ∧
        ∀ w : H1Function Q, Interfaces.Energy.isBlockPotentialOn e F ω w →
          IsDivFormWeakSolutionOn A Q w 0 := by
  filter_upwards [Grad.ae_stationary_gradient_harmonic hP hκ ν.1 e F hF] with ω hw
  obtain ⟨_, hw⟩ := hw
  intro z j Q A
  have hdom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp hdom.isBoundedDomain.isBounded
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * r) (show (1 : ℝ) < 3 by norm_num)
  let M : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
  have hU : (triadicCube d M : Set (Vec d)) = openCubeSet (originCube d (M.val : ℤ)) := by
    rw [← Tiling.tiling_cubeDomain_origin_eq_triadicCube d M, cubeDomain_coe]
  have hsub : Q ⊆ (triadicCube d M : Set (Vec d)) := by
    have he := ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube (0 : Vec d) (M.val : ℤ)
    rw [translateSet_zero] at he
    rw [hU, ← he, Classical.openCube_eq_supBall 0 (by positivity)]
    refine hr.trans (Metric.ball_subset_ball ?_)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm r, zpow_natCast]
    exact hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  let : IsFiniteMeasure (volumeMeasureOn Q) := hdom.isFiniteMeasure_restrict_volume
  obtain ⟨B, _, hEll⟩ := blocksetup_coefficient_elliptic hdom ν (κ ω) (hκ.2.1 ω)
    (hκ.2.2.1 ω)
  have ha := (hw M).2.2.2.restrict_of_isOpen_of_isEllipticFieldOn
    (by rw [hU]; exact isOpen_openCubeSet _) hdom.isOpen hsub hEll
  obtain ⟨⟨u, hu⟩, hflux⟩ := ha
  refine ⟨⟨u, Eventually.of_forall (congrFun hu)⟩, fun w hw => ?_⟩
  intro φ
  change _ = -(∫ x in Q, vecDot (0 : Vec d) (φ.toH1Function.grad x))
  simp only [vecDot_zero_left, integral_zero, neg_zero]
  have hflux' := (IsSolenoidalOn.congr_ae (hw.symm.mono fun x hx => congrArg (matVecMul (A x)) hx)
    hflux) φ
  exact hflux'

/-- The order-one oscillation bound on the parent cube, with the same
normalized ellipticity factor as the block moment estimate. -/
theorem exists_blocksetup_coarse_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℤ) (z : Vec d) (ν σ : {v : ℝ // 0 < v})
        (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x),
      let Q := openCube z ((3 : ℝ) ^ ℓ)
      let A := fun x => ν.1 • (1 : Mat d) + k x
      ∀ u : H1Function Q, IsDivFormWeakSolutionOn A Q u 0 →
      let L := blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z k hskew false)
      let D := Interfaces.Energy.blockNormalizedEnergy ν σ Q u.grad
      (3 : ℝ) ^ (-ℓ) * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun) ≤
        C * Real.sqrt L * D := by
  obtain ⟨C, hC, hbound⟩ := cgPoincareStmt_cond d
  refine ⟨C, hC, ?_⟩
  intro ℓ z ν σ k hskew Q A u hu L D
  obtain ⟨B, hB, hEll⟩ := blocksetup_coefficient_elliptic
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ ℓ)) ν k k.continuous hskew
  have hsym (x : Vec d) (_hx : x ∈ Q) : symmPart (A x) = ν.1 • (1 : Mat d) := by
    rw [symmPart_eq_smul_add_transpose, matTranspose]
    unfold A
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hskew]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  let F := Affine.centeredAffineCoeffFamily ν.2 hB hEll
  let G := blockCenteredCoeffFamily ν z k hskew false
  let R := originCube d ℓ
  have he : CoeffOn.AEEq (F.coeffOn R) (G.coeffOn R) := by
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet R)] with x hx
    dsimp only [F, G]
    rw [Affine.centered_affine_coeff_apply ν.2 hB hEll hx, block_centeredCoeff_apply]
  have heL := Algsuperdiff.Section24.Sensitivity.Provider.LambdaUnconditional.lambdaSq_inv_eq_of_aeeq_of_openCubeSet_subset
    (Set.Subset.rfl : openCubeSet R ⊆ openCubeSet R) F G he
    (s := 1 / 4) (q := .finite 2) (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])
  have H := (hbound ℓ z ν σ ν B ν.2 σ.2 ν.2 hB A hEll hsym u hu).1
  change _ ≤ C * Real.sqrt (σ.1 * (lambdaSq R (1 / 4) (.finite 2) F)⁻¹) * _ at H
  rw [heL] at H
  exact H

end SpontaneousStochasticity.Blocksetup
