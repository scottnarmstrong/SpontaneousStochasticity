module

public import SpontaneousStochasticity.Interfaces.Fixed
public import Homogenization.PDE.Harmonic
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Grad.AffineRealization
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.H1.Algebra.H1Function
import SpontaneousStochasticity.Tiling.CubeCoordinates
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The common harmonic representative on translated physical cubes -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Homogenization MeasureTheory Filter Grad Interfaces.Fixed Algsuperdiff.Section4.Support
open scoped ENNReal Topology

private theorem fixed_openCube_subset_exhaustion {d : ℕ} (z : Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℕ+, openCube z R ⊆ triadicCube d M := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3 : ℝ) by norm_num)).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := ((tendsto_atTop.1 ht (R + 2 * dist z 0))).exists
  let M : ℕ+ := ⟨k + 1, Nat.zero_lt_succ k⟩
  refine ⟨M, ?_⟩
  change openCube z R ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ (k + 1))
  rw [Classical.openCube_eq_supBall z hR, Classical.openCube_eq_supBall _ (by positivity)]
  intro x hx
  apply Metric.mem_ball.mpr
  have hx' := (dist_triangle x z 0).trans_lt
    (add_lt_add_of_lt_of_le (Metric.mem_ball.mp hx) (le_refl (dist z 0)))
  change R + 2 * dist z 0 ≤ (3 : ℝ) ^ (k + 1) at hk
  linarith only [hx', hk]

/-- On one full event the stationary gradient has one affine-plus-corrector
potential which is weakly harmonic on every physical cube. Subtracting the
affine part gives a representative of the stationary corrector. -/
theorem ae_harmonic_representative {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    ∀ᵐ ω ∂P.toMeasure, ∃ u : Vec d → ℝ,
      let a := fun x => ν • (1 : Mat d) + κ ω x
      let G := fun x => e + (shellRealization F ω x).toVec
      let φ := fun x => u x - vecDot e x
      (∀ (z : Vec d) (j : ℤ),
        let Q := openCube z ((3 : ℝ) ^ j)
        ∀ {l L : ℝ}, IsEllipticFieldOn l L Q a →
          ∃ v : H1Function Q, v.toFun = u ∧ v.grad = G ∧ IsDivFormWeakSolutionOn a Q v 0) ∧
      isFixedCutoffCorrector F ω φ ∧
        ∀ (z : Vec d) (j : ℤ), MemLp φ 2 (volumeMeasureOn (openCube z ((3 : ℝ) ^ j))) := by
  filter_upwards [ae_stationary_gradient_harmonic hP hκ ν e F hF] with ω hu
  obtain ⟨u, hu⟩ := hu
  let a := fun x => ν • (1 : Mat d) + κ ω x
  let G := fun x => e + (shellRealization F ω x).toVec
  let φ := fun x => u x - vecDot e x
  have hφ (M : ℕ+) :
      MemScalarL2 (triadicCube d M) φ ∧
      GradMemL2On (triadicCube d M) (fun x => (shellRealization F ω x).toVec) ∧
      HasWeakGradientOn (triadicCube d M) φ (fun x => (shellRealization F ω x).toVec) := by
    let V : Set (Vec d) := triadicCube d M
    have hV : IsOpenBoundedConvexDomain V := by
      rw [show V = (triadicCube d M : Set (Vec d)) from rfl,
        ← Tiling.tiling_cubeDomain_origin_eq_triadicCube d M, Book.Ch02.cubeDomain_coe]
      exact isOpenBoundedConvexDomain_openCubeSet _
    let : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
    let v : H1Function V := ⟨u, G, (hu M).1, (hu M).2.1, (hu M).2.2.1⟩
    let ℓ := H1Function.affineOnIsSobolevRegularDomain hV.isSobolevRegularDomain e
    let w := v + -ℓ
    have hw : w.toFun = φ := by
      funext x
      simp only [w, H1Function.add_toFun, H1Function.neg_toFun, v, φ, ℓ,
        H1Function.affineOnIsSobolevRegularDomain_apply, sub_eq_add_neg, vecDot]
    have hg : w.grad = fun x => (shellRealization F ω x).toVec := by
      funext x
      change (e + (shellRealization F ω x).toVec) + (-1 : ℝ) • ℓ.grad x = _
      rw [H1Function.affineOnIsSobolevRegularDomain_grad, neg_one_smul]
      abel
    exact ⟨hw ▸ w.memL2, hg ▸ w.gradMemL2, hg ▸ hw ▸ w.hasWeakGradient⟩
  refine ⟨u, ?_, hφ, ?_⟩
  · intro z j Q l L ha
    obtain ⟨M, hQ⟩ := fixed_openCube_subset_exhaustion z (zpow_pos (show (0 : ℝ) < 3 by norm_num) j)
    let V : Set (Vec d) := triadicCube d M
    let v : H1Function V := ⟨u, G, (hu M).1, (hu M).2.1, (hu M).2.2.1⟩
    let hQdom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
    let : IsFiniteMeasure (volumeMeasureOn Q) := hQdom.isFiniteMeasure_restrict_volume
    let w := v.restrict hQdom.isOpen hQ
    have hh := IsAHarmonicGradient.restrict_of_isOpen_of_isEllipticFieldOn
      (hu M).2.2.2 (triadicCube d M).isOpen hQdom.isOpen hQ ha
    refine ⟨w, rfl, rfl, fun ψ => ?_⟩
    change (∫ x in Q, vecDot (matVecMul (a x) (G x)) (ψ.toH1Function.grad x)) =
      -∫ x in Q, vecDot (0 : Vec d) (ψ.toH1Function.grad x)
    simpa only [vecDot_zero_left, integral_zero, neg_zero] using hh.2 ψ
  · intro z j
    obtain ⟨M, hQ⟩ := fixed_openCube_subset_exhaustion z (zpow_pos (show (0 : ℝ) < 3 by norm_num) j)
    exact (hφ M).1.mono_measure (Measure.restrict_mono hQ le_rfl)

end SpontaneousStochasticity.Deductions.Slopes
