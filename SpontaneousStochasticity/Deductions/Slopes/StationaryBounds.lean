module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
public import SpontaneousStochasticity.Deductions.Slopes.AffineInputs
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Fixed.Depth
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import SpontaneousStochasticity.Deductions.Slopes.PhysicalSubsequence
import SpontaneousStochasticity.Deductions.Slopes.DeterministicBounds
import SpontaneousStochasticity.Deductions.Slopes.Realization
import SpontaneousStochasticity.Deductions.Slopes.Subsequence
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Fixed.ShellDepth
import SpontaneousStochasticity.Grad.Realization
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # Pathwise stationary energy and corrector decay above the good depth -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Homogenization MeasureTheory Filter Grad Fixed Interfaces.Fixed BlockExpansion
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Topology

private theorem symmPart_viscous_skew {d : ℕ} (ν : ℝ) (K : Mat d)
    (hK : K.transpose = -K) : symmPart (ν • (1 : Mat d) + K) = ν • 1 := by
  rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hK]
  rw [show ν • (1 : Mat d) + K + (ν • 1 + -K) = (2 * ν) • (1 : Mat d) by
    rw [mul_smul, two_smul]
    abel, smul_smul]
  rw [← mul_assoc]
  norm_num

/-- On a common event for a finite collection of stationary gradients,
the base energy and the concentric oscillations are controlled by each
field's finite good depth. -/
theorem exists_stationary_bounds (htest : fluxTestStmt) (hlocal : AffineExcessInput)
    (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CE CO : ℝ, 0 < δ ∧ 0 < CE ∧ 0 < CO ∧
      ∀ {ι : Type} [Fintype ι] {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (_hP : ShellLaw d γ cstar P) {r : ℤ} {radius : ℝ}
        {κ : ι → ShellSequence d → Vec d → Mat d}
        (hκ : ∀ i, Blocks.IsStationarySkewField P (κ i) radius)
        (ν s : {v : ℝ // 0 < v}) (e : ι → Vec d) (F : ι → ShellGradientL2 P),
        (∀ i, vecNormSq (e i) = 1) →
        (∀ i, IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ i ω 0) (e i) (F i)) →
        ∀ᵐ ω ∂P.toMeasure, ∀ i, ∃ φ : Vec d → ℝ, isFixedCutoffCorrector (F i) ω φ ∧
          ∀ (z : Vec d) (X : ℕ),
            fixedCutoffDepth r α δ (fun j => Interfaces.Defect.fixedCutoffDefect
              (Defect.finiteRangeCoeffFamily (hκ i) ν) s j z ω) ≤ (X : ℕ∞) →
            ν.1 * volumeAverage (openCube z ((3 : ℝ) ^ r))
              (fun x => vecNormSq (e i + (shellRealization (F i) ω x).toVec)) ≤
                CE * (3 : ℝ) ^ (d * X) * s.1 ∧
            ∀ n : ℤ, r ≤ n →
              oscillationScaled n (openCube z ((3 : ℝ) ^ n)) φ ≤
                CO * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (X : ℝ)) * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)) := by
  obtain ⟨b, hb, δ, CE, CO, hδ, hCE, hCO, H⟩ := exists_deterministic_bounds hlocal d hα
  refine ⟨δ, CE, CO, hδ, hCE, hCO, ?_⟩
  intro ι _ γ cstar P hP r radius κ hκ ν s e F he hF
  obtain ⟨N, hN, hsub⟩ := exists_physical_subsequence htest hP r hb F (fun i => (hF i).1)
  have hsol := ae_all_iff.2 fun i => ae_harmonic_representative hP (hκ i) ν.1 (e i) (F i) (hF i)
  filter_upwards [hsub, hsol] with ω ho hsol
  intro i
  obtain ⟨u, hsol, hφ, hmem⟩ := hsol i
  refine ⟨fun x => u x - vecDot (e i) x, hφ, ?_⟩
  intro z X hX
  let a (x : Vec d) := ν.1 • (1 : Mat d) + κ i ω x
  let Q (n : ℤ) := openCube z ((3 : ℝ) ^ n)
  have hell (j : ℤ) := exists_fixed_skew_elliptic_on_openCube ν (κ i ω)
    ((hκ i).2.1 ω) ((hκ i).2.2.1 ω) z j
  choose L hL ha using hell
  have hh (j : ℤ) := hsol z j (ha j)
  choose v hv using hh
  have hsym (j : ℤ) (x : Vec d) (_hx : x ∈ Q j) : symmPart (a x) = ν.1 • (1 : Mat d) :=
    symmPart_viscous_skew ν.1 _ ((hκ i).2.2.1 ω x)
  have hdepth : openCubeFixedCutoffDepth a r z s.1 α δ (fun _ => ν.1) L
      (fun _ => ν.2) hL ha ≤ (X : ℕ∞) := by
    refine le_of_eq_of_le (congrArg (fixedCutoffDepth r α δ) (funext fun j => ?_)) hX
    exact fixed_physical_defect_eq (hκ i) ν ω z j s.1 ν.2 (hL j) (ha j)
  obtain ⟨M, hM, hres⟩ := progression_subsequence hN b X
  let ρ : Fin b := ⟨X % b, Nat.mod_lt _ hb⟩
  have hstart : Tendsto (fun n =>
      let j : ℤ := r + ((X + b * M n : ℕ) : ℤ)
      oscillationScaled j (Q j) (fun x => u x - vecDot (e i) x)) atTop (𝓝 0) := by
    refine (ho i _ hφ z ρ).congr' (hres.mono fun n hn => ?_)
    dsimp only [ρ, Q]
    rw [hn]
  have he' : slopeMagnitude (e i) = 1 := by rw [slopeMagnitude, he i, Real.sqrt_one]
  exact H z r a ν.1 s.1 ν.2 s.2 (fun _ => ν.1) L (fun _ => ν.2) hL ha hsym X hdepth
    v u (e i) (fun x => e i + (shellRealization (F i) ω x).toVec) he'
    (fun j => (hv j).1) (fun j => (hv j).2.1) (fun j => (hv j).2.2) (hmem z) M hM hstart

end SpontaneousStochasticity.Deductions.Slopes
