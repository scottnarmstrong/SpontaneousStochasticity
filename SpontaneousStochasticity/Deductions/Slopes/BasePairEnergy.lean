module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
public import SpontaneousStochasticity.Deductions.Slopes.AffineInputs
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Deductions.Slopes.StationaryBounds
import SpontaneousStochasticity.Fixed.ShellDepth
import SpontaneousStochasticity.Fixed.DepthInterface
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The common-depth energy estimate for the two orientations -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Fixed Interfaces.Fixed BlockExpansion
open scoped ENNReal

private theorem fixed_pair_energy_normSq {d : ℕ} (e : Vec d) (g : HilbertVec d) :
    vecNormSq (e + g.toVec) = ‖HilbertVec.ofVec e + g‖ ^ 2 := by
  rw [HilbertVec.norm_sq_eq_sum_sq, vecNormSq, vecDot]
  apply Finset.sum_congr rfl
  intro i _
  exact (pow_two _).symm

/-- An upper bound for the common finite depth bounds the base-cube
energy of both orientations on the same event. -/
theorem exists_base_energy_pair (htest : fluxTestStmt) (hlocal : AffineExcessInput) (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CE : ℝ, 0 < δ ∧ 0 < CE ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
        (ν s : {v : ℝ // 0 < v}) (r : ℤ) (e z : Vec d) (F Ft : ShellGradientL2 P),
        vecNormSq e = 1 →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft →
        let X (ω : ShellSequence d) := fixedCutoffDepth r α δ fun j =>
          HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
            (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)) (scalarMatrix s.1)
        ∀ᵐ ω ∂P.toMeasure, ∀ k : ℕ, X ω ≤ (k : ℕ∞) →
          ν.1 * Interfaces.Fixed.fixedCutoffEnergy F Ft e z r ω ≤ CE * (3 : ℝ) ^ (d * k) * s.1 := by
  obtain ⟨δ, C, _, hδ, hC, _, hB⟩ := exists_stationary_bounds htest hlocal d hα
  refine ⟨δ, 2 * C, hδ, by positivity, ?_⟩
  intro γ cstar P hP κ ρ hκ ν s r e z F Ft he hF hFt X
  let hκt := stationarySkewField_neg hκ
  have htr (ω : ShellSequence d) :
      (ν.1 • (1 : Mat d) + κ ω 0).transpose = ν.1 • (1 : Mat d) + -κ ω 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  have hFt' : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + -κ ω 0) e Ft := by
    simp only [htr] at hFt
    exact hFt
  let Q := openCube z ((3 : ℝ) ^ r)
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ r)).isFiniteMeasure_restrict_volume
  let g (W : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + W ω
  have hgi (W : ShellGradientL2 P) :
      ∀ᵐ ω ∂P.toMeasure, MemLp (shellRealization (g W) ω) 2 (volumeMeasureOn Q) :=
    ae_memLp_two_shellRealization hP
      (measurable_const.add (Lp.stronglyMeasurable W).measurable)
      ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp W)) _
  let K (i : Bool) : ShellSequence d → Vec d → Mat d := if i then (fun ω x => -κ ω x) else κ
  let W (i : Bool) : ShellGradientL2 P := if i then Ft else F
  have hK (i : Bool) : Blocks.IsStationarySkewField P (K i) ρ := by
    cases i
    · exact hκ
    · exact hκt
  have hW (i : Bool) : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + K i ω 0) e (W i) := by
    cases i
    · exact hF
    · exact hFt'
  have hpair := hB hP (r := r) hK ν s (fun _ => e) W (fun _ => he) hW
  filter_upwards [hpair, hgi F, hgi Ft] with ω hω hi hit
  obtain ⟨_, _, hA⟩ := hω false
  obtain ⟨_, _, hAt⟩ := hω true
  intro k hk
  have hkt : fixedCutoffDepth r α δ (fun j => Interfaces.Defect.fixedCutoffDefect
      (Defect.finiteRangeCoeffFamily (hK true) ν) s j z ω) ≤ (k : ℕ∞) :=
    ((fixed_finiteRange_depth_geometry hκ ν r s α δ).2.2 z ω).trans_le hk
  have h₁ := (hA z k hk).1
  have h₂ := (hAt z k hkt).1
  change ν.1 * volumeAverage Q (fun x => vecNormSq (e + (shellRealization F ω x).toVec)) ≤ _ at h₁
  change ν.1 * volumeAverage Q (fun x => vecNormSq (e + (shellRealization Ft ω x).toVec)) ≤ _ at h₂
  simp only [fixed_pair_energy_normSq] at h₁ h₂
  unfold Interfaces.Fixed.fixedCutoffEnergy
  rw [show (fun x => ‖HilbertVec.ofVec e + shellRealization F ω x‖ ^ 2 +
      ‖HilbertVec.ofVec e + shellRealization Ft ω x‖ ^ 2) =
      (fun x => ‖shellRealization (g F) ω x‖ ^ 2) +
        (fun x => ‖shellRealization (g Ft) ω x‖ ^ 2) from rfl,
    volumeAverage_add ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
      ((memLp_two_iff_integrable_sq_norm hit.aestronglyMeasurable).mp hit), mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The probability-one base estimate uses the same finite depth for both
orientations. Its deterministic constants depend only on the dimension and
the defect exponent. -/
theorem exists_base_energy_at (htest : fluxTestStmt) (hlocal : AffineExcessInput) (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CE : ℝ, 0 < δ ∧ 0 < CE ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
        (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
        (ν s : {v : ℝ // 0 < v}) (e z : Vec d) (F Ft : ShellGradientL2 P),
        vecNormSq e = 1 →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft →
        ∀ δ' : ℝ, δ' ≤ δ → ∀ X : Vec d → ShellSequence d → ℕ∞,
          (∀ y ω, isFixedCutoffDepth (Defect.finiteRangeCoeffFamily hκ ν) s r α δ' y ω (X y ω)) →
          (∀ᵐ ω ∂P.toMeasure, X z ω < ⊤) →
          fixedCutoffBaseEnergyAt ν F Ft e z r s CE X := by
  obtain ⟨δ, CE, hδ, hCE, H⟩ := exists_base_energy_pair htest hlocal d hα
  refine ⟨δ, CE, hδ, hCE, ?_⟩
  intro γ cstar P hP κ r hκ ν s e z F Ft he hF hFt δ' hδ' X hX hfin
  filter_upwards [hfin, H hP hκ ν s r e z F Ft he hF hFt] with ω hω hB
  let η (j : ℤ) := Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s j z ω
  let k := (X z ω).toNat
  have heq : fixedCutoffDepth r α δ' η = (k : ℕ∞) :=
    ((fixed_isCutoffDepth_iff _ _ _ _ _ _ _ _).mp (hX z ω)).symm.trans
      (ENat.natCast_toNat_eq_self.mpr hω.ne).symm
  have htests := (fixedCutoffDepth_le_natCast_iff r α δ' η k).mp heq.le
  refine ⟨hω, hB k ((fixedCutoffDepth_le_natCast_iff r α δ η k).mpr fun j hj => ?_)⟩
  exact (htests j hj).trans (mul_le_mul_of_nonneg_right hδ' (by positivity))

end SpontaneousStochasticity.Deductions.Slopes
