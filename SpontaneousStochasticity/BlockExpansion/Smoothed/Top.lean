module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
public import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Energy.StationaryMoment
import SpontaneousStochasticity.Energy.AverageMoment
import SpontaneousStochasticity.Fixed.IntegratedEnergy
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Fixed-cutoff energy moments for both signs -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel)
open Interfaces.Fixed Energy FractionalNecas

theorem signed_field (hP : ShellLaw d γ cstar P) (r : ℤ) (adj : Bool) :
    Blocks.IsStationarySkewField P (signedSkew r adj) (Real.sqrt d * (3 : ℝ) ^ r) := by
  have H := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
  cases adj
  · exact H
  · exact stationarySkewField_neg H

theorem normalized_measure (z : Vec d) (r : ℤ) :
    (volume (cube z r))⁻¹ • volume.restrict (cube z r) = necasCubeMeasure z ((3 : ℝ) ^ r) := by
  have hr : 0 < (3 : ℝ) ^ r := by positivity
  rw [necas_cube_measure_eq_restrict z hr, cube, Classical.volume_openCube_side z hr,
    ENNReal.ofReal_inv_of_pos (pow_pos hr d)]

theorem volume_lt (z : Vec d) (j : ℤ) : volume (cube z j) < ∞ := by
  rw [cube, Classical.volume_openCube_side _ (by positivity)]
  exact ENNReal.ofReal_lt_top

theorem normalized_prob (z : Vec d) (j : ℤ) :
    IsProbabilityMeasure (necasCubeMeasure z ((3 : ℝ) ^ j)) := by
  have hr : 0 < (3 : ℝ) ^ j := by positivity
  refine ⟨?_⟩
  rw [necas_cube_measure_eq_restrict z hr, Measure.smul_apply, Measure.restrict_apply_univ,
    Classical.volume_openCube_side z hr, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le _)),
    inv_mul_cancel₀ (pow_pos hr d).ne', ENNReal.ofReal_one]

theorem energy_eq (hP : ShellLaw d γ cstar P) (ν s : ℝ) (e z : Vec d) (j : ℤ)
    (F : ShellGradientL2 P) :
    ∀ᵐ ω ∂P.toMeasure, energy ν s (cube z j) (blockGradientRealization e F ω) =
      ENNReal.ofReal (blockNormalizedEnergy ν s (cube z j) (blockGradientRealization e F ω)) := by
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hm : Measurable G := measurable_const.add (Lp.stronglyMeasurable F).measurable
  have hr : 0 < (3 : ℝ) ^ j := by positivity
  let η := necasCubeMeasure z ((3 : ℝ) ^ j)
  let : IsProbabilityMeasure η := normalized_prob z j
  filter_upwards [ae_memLp_two_shellRealization hP hm hG η] with ω hω
  rw [energy, spatialL2, normalized_measure, blockNormalizedEnergy,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hh : HilbertVec.ofVec ∘ blockGradientRealization e F ω = shellRealization G ω := by
    funext x
    exact (HilbertVec.ofVecL d).map_add _ _
  rw [hh, ← block_normalizedL2On_eq_eLpNorm z hr hω, ← hh]
  rfl

private theorem energy_sq_pair_eq_fixed {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν σ : ℝ) (hνσ : 0 ≤ ν / σ) (z : Vec d) (r : ℤ) (e : Vec d)
    (F Ft : Grad.ShellGradientL2 P) :
    let Q := openCube z ((3 : ℝ) ^ r)
    let D (W : Grad.ShellGradientL2 P) (ω : ShellSequence d) :=
      blockNormalizedEnergy ν σ Q (blockGradientRealization e W ω)
    (fun ω => D F ω ^ 2 + D Ft ω ^ 2) =ᵐ[P.toMeasure]
      (fun ω => ν / σ * fixedCutoffEnergy F Ft e z r ω) := by
  intro Q D
  let η : Measure (Vec d) := volume.restrict Q
  have hQ : volume Q < ∞ := by
    change volume (openCube z ((3 : ℝ) ^ r)) < ∞
    rw [Classical.volume_openCube_side z (by positivity)]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr hQ.ne
  let g (W : Grad.ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + W ω
  have hgi (W : Grad.ShellGradientL2 P) :
      ∀ᵐ ω ∂P.toMeasure, Integrable (fun x => ‖Grad.shellRealization (g W) ω x‖ ^ 2) η := by
    have hg : MemLp (g W) 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp W)
    have hm : Measurable (g W) := measurable_const.add (Lp.stronglyMeasurable W).measurable
    filter_upwards [Grad.ae_memLp_two_shellRealization hP hm hg η] with ω hω
    exact (memLp_two_iff_integrable_sq_norm hω.aestronglyMeasurable).mp hω
  filter_upwards [hgi F, hgi Ft] with ω hF hFt
  dsimp only [D]
  rw [block_normalized_energy_sq hνσ, block_normalized_energy_sq hνσ, ← mul_add]
  congr 1
  unfold fixedCutoffEnergy
  exact (volumeAverage_add hF hFt).symm

/-- Proposition 4.10 gives an order 256 bound on the root energy, also
when the adjoint gradient is chosen as the first member of the pair. -/
theorem top_energy (stat : stationaryGradientsStmt) (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ K t : ℝ, 0 < K ∧ 0 < t ∧ ∀ γ : ℝ, 0 < γ → γ ≤ t →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m j : ℤ), m ≤ j → ∀ (adj : Bool) (e : Vec d),
    Book.Ch02.vecNorm e = 1 →
    Moment P 256 K (fun ω => blockNormalizedEnergy ν (effectiveDiffusivity P hP m ν)
      (cube 0 j) (gradient hP ν m adj e ω)) := by
  obtain ⟨t, ht, _, H⟩ := Fixed.fixedCutoffEnergyStmt_holds d cstar hc
  obtain ⟨C, hC, HC⟩ := H 128 (by norm_num)
  refine ⟨Real.sqrt C, t, Real.sqrt_pos.mpr hC, ht, ?_⟩
  intro γ hγ hsmall P hP ν m j hj adj e he
  let κ := signedSkew (d := d) m adj
  let G : {a : MeasurableSpace (ShellSequence d) // a ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel _⟩
  have hG : isFixedCutoffField γ m m κ G := by
    refine ⟨adj, Or.inl ⟨rfl, rfl, ?_⟩⟩
    funext ω x
    cases adj <;> simp [κ, signedSkew]
  let F := correction hP ν m adj e
  let Ft := correction hP ν m (!adj) e
  have hF := ((stat d γ cstar P hP m ν adj).2 e).1
  have hFt := ((stat d γ cstar P hP m ν (!adj)).2 e).1
  have heq : (fun ω => coeff ν m (!adj) ω 0) =
      (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      (signed_field hP m adj).2.2.1]
    cases adj <;> simp [coeff, signedSkew]
  rw [heq] at hFt
  have he' : vecNormSq e = 1 := by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he, one_pow]
  have hpair := HC γ hγ hsmall P hP ν m m κ G hG e 0 he' j hj F Ft hF hFt
  let s := (effectiveDiffusivity P hP m ν : ℝ)
  have hνs : 0 ≤ ν.1 / s := div_nonneg ν.2.le (effectiveDiffusivity P hP m ν).2.le
  rw [show ENNReal.ofReal (128 : ℝ) = 128 by norm_num,
    ← eLpNorm_congr_ae (energy_sq_pair_eq_fixed hP ν.1 s hνs 0 j e F Ft)] at hpair
  have hm := block_normalized_energy_aestronglyMeasurable hP ν.1 s _ (volume_lt 0 j) e F
  unfold Moment
  rw [show ENNReal.ofReal (256 : ℝ) = 256 by norm_num]
  exact (block_top_energy_of_square_sum _ _ _ hm hC.le hpair).2

end SpontaneousStochasticity.BlockExpansion.Smoothed
