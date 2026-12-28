module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Blocksetup.Gauges
import Algsuperdiff.Section3.Provider.BadEvents.LiteralMeasurabilityEngine
import Algsuperdiff.Section3.Provider.CoarseEllipticity.DoubledAdjointEllipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties
import SpontaneousStochasticity.Defect.Class

/-! # The translated cutoff input for inverse ellipticity -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.CoarseEllipticity
open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Blocksetup Interfaces.Fixed
open scoped ENNReal

/-- The on-cube coefficient of the centered family in the forward orientation. -/
theorem block_centeredCoeff_apply {d : ℕ} (ν : {v : ℝ // 0 < v}) (z : Vec d)
    (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x)
    (Q : TriadicCube d) (x : Vec d) :
    ((blockCenteredCoeffFamily ν z k hskew false).coeffOn Q).toCoeffField x =
      ν.1 • (1 : Mat d) + k (x + z) := by
  simp only [blockCenteredCoeffFamily, Bool.false_eq_true, ite_false,
    Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
    Ch04.coeffOnOfAEEllipticOn_toCoeffField]
  rfl

/-- Transposition preserves the block's normalized inverse lower ellipticity. -/
theorem block_inverse_ellipticity_orient {d : ℕ} (ν : {v : ℝ // 0 < v}) (z : Vec d)
    (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x)
    (ℓ : ℤ) (σ : ℝ) (adjoint : Bool) :
    blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z k hskew adjoint) =
      blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z k hskew false) := by
  cases adjoint with
  | false => rfl
  | true =>
    let F := blockCenteredCoeffFamily ν z k hskew false
    let G := blockCenteredCoeffFamily ν z k hskew true
    have hFG (Q : TriadicCube d) : CoeffOn.AEEq (G.coeffOn Q) ((adjointFamily F).coeffOn Q) := by
      apply Filter.Eventually.of_forall
      intro x
      rw [adjointFamily_coeffOn, CoeffOn.transpose_apply, block_centeredCoeff_apply]
      change _ = (ν.1 • (1 : Mat d) + k (x + z)).transpose
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
      rfl
    change σ * (lambdaSq (originCube d ℓ) (1 / 4) (.finite 2) G)⁻¹ = _
    rw [lambdaSq_eq_ofAEEq hFG, lambdaSq_adjointFamily]

/-- The normalized inverse ellipticity of any retained-shell realization is
measurable on the ambient shell sample space. -/
theorem block_inverse_ellipticity_measurable {d : ℕ} [NeZero d] (ν : {v : ℝ // 0 < v})
    (z : Vec d) (ℓ b : ℤ) (omitted flip : Finset ℤ) (σ : ℝ) (adjoint : Bool) :
    Measurable (fun ω : ShellSequence d =>
      blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z
        (Blocks.retainedShellSum b omitted flip ω)
        (Blocks.retainedShellSum_skew b omitted flip ω) adjoint)) := by
  simp_rw [block_inverse_ellipticity_orient ν z _ _ ℓ σ adjoint]
  let T : C(Vec d, Vec d) := ⟨fun x => x + z, continuous_id.add continuous_const⟩
  let k := fun ω : ShellSequence d => (Blocks.retainedShellSum b omitted flip ω).comp T
  let X := fun ω => Grad.skewRegCoeff ν.1 (k ω)
  have hk : Measurable (Blocks.retainedShellSum (d := d) b omitted flip) :=
    (Blocks.measurable_retainedShellSum _ _ _).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hkm : Measurable k := (ContinuousMap.continuous_precomp T).measurable.comp hk
  have hX : Measurable X := (Grad.measurable_skewRegCoeff ν.1).comp hkm
  have hE (ω : ShellSequence d) : Ch04.AELocallyUniformlyEllipticField (X ω) :=
    Grad.skewRegCoeff_locallyUniformlyElliptic ν.1 ν.2 (k ω) fun x =>
      Blocks.retainedShellSum_skew _ _ _ ω (x + z)
  have h := measurable_comp_lambdaSqCoeffField_inv hX hE (originCube d ℓ)
    (by norm_num : (0 : ℝ) < 1 / 4) (.finite 2) (by norm_num [MultiscaleExponent.IsAdmissible])
  have he (ω : ShellSequence d) :
      blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z
        (Blocks.retainedShellSum b omitted flip ω)
        (Blocks.retainedShellSum_skew b omitted flip ω) false) =
      σ * (Ch04.lambdaSqCoeffField (originCube d ℓ) (1 / 4) (.finite 2) (X ω))⁻¹ := by
    unfold Ch04.lambdaSqCoeffField
    rw [dite_eq_left (hE ω)]
    rfl
  simp_rw [he]
  exact measurable_const.mul h

private theorem blocksetup_cutoff_family_translate {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (ω : ShellSequence d) (Q : TriadicCube d) :
    CoeffOn.AEEq
      ((blockCenteredCoeffFamily ν z (Blocks.retainedShellSum m ∅ ∅ ω)
        (Blocks.retainedShellSum_skew m ∅ ∅ ω) false).coeffOn Q)
      ((Defect.finiteRangeCoeffFamily (Blocks.retainedShellSum_cutoff_isStationarySkewField hP m) ν
        (ShellField.translateSequence z ω)).coeffOn Q) := by
  apply Filter.Eventually.of_forall
  intro x
  rw [block_centeredCoeff_apply, Defect.finiteRangeCoeffFamily,
    Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
    Ch04.coeffOnOfAEEllipticOn_toCoeffField]
  change _ = ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅
    (ShellField.translateSequence z ω) x
  rw [Blocks.retainedShellSum_translate]

private theorem blocksetup_cutoff_inverse_le_relative {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (σ : {s : ℝ // 0 < s}) :
    let K := ((25 : ℝ) * Real.exp 4) * Real.rpow (1 / 4) (2 / 2 - 2 / 1)
    σ.1 * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤
      K * CoarseObservables.relativeCoarseEllipticity Q a (1 / 32) σ := by
  intro K
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (Real.rpow_nonneg (by norm_num) _)
  have ha := lambdaSqFinite_inv_le_change_exponent Q a (s := 1 / 4) (p := 1) (q := 2)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hb : (lambdaSq Q (1 / 4) (.finite 1) a)⁻¹ ≤ (lambdaSq Q (1 / 32) (.finite 1) a)⁻¹ :=
    inv_anti₀ (lambdaSq_pos Q a (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible]))
      (lambdaSq_mono Q a (by norm_num) (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible]))
  calc
    _ ≤ σ.1 * (K * (lambdaSq Q (1 / 4) (.finite 1) a)⁻¹) :=
      mul_le_mul_of_nonneg_left ha σ.2.le
    _ = K * (σ.1 * (lambdaSq Q (1 / 4) (.finite 1) a)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb σ.2.le).trans
      (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr σ.2.le)
        (LambdaSq_nonneg Q a (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible]))))) hK

/-- The cutoff branch of the inverse ellipticity moment bounds. -/
theorem block_cutoff_inverse_ellipticity_moments_cond (h_fixed : fixedCutoffIStmt)
    (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m ℓ : ℤ), m ≤ ℓ → ∀ (z : Vec d) (adjoint : Bool),
      let L := fun ω => blockInverseEllipticity ℓ (effectiveDiffusivity P hP m ν)
        (blockCenteredCoeffFamily ν z (Blocks.retainedShellSum m ∅ ∅ ω)
          (Blocks.retainedShellSum_skew m ∅ ∅ ω) adjoint)
      MemLp L (ENNReal.ofReal p) P.toMeasure ∧
        eLpNorm L (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨A₁, c, α, B, γ₀, Cp, nδ, _hA₁, hdefect, hγ₀, hγ₀32, hfield⟩ :=
    h_fixed d cstar hcstar
  obtain ⟨_, _, _, hCp, hdecay⟩ := hdefect
  refine ⟨γ₀, hγ₀, hγ₀32, ?_⟩
  intro p hp
  let K := ((25 : ℝ) * Real.exp 4) * Real.rpow (1 / 4) (2 / 2 - 2 / 1)
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨K * Cp p, mul_pos hK (hCp p hp), ?_⟩
  intro γ hγ hsmall P hP ν m ℓ hm z adjoint L
  let κ : ShellSequence d → Vec d → Mat d := fun ω x => Blocks.retainedShellSum m ∅ ∅ ω x
  let G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel _⟩
  have hIs : isFixedCutoffField γ m m κ G := by
    refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
    simp only [Bool.false_eq_true, ite_false, one_smul, κ]
  have hclass := (hfield γ hγ hsmall P hP ν m m κ G hIs).1
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  let σ := effectiveDiffusivity P hP m ν
  have heff := Grad.retainedCutoff_shellEffectiveConductivity_eq hP m ν
  dsimp only at heff
  have hσ : 0 < Grad.shellEffectiveConductivity (Grad.shellSkewCoeffLaw P ν hκ) := heff.symm ▸ σ.2
  have hn := ((hdecay γ cstar P hP κ ν m).1 p hp).1 hclass hκ hσ ℓ hm z
  dsimp only at hn
  let Z := fun ω => CoarseObservables.relativeCoarseEllipticity (originCube d ℓ)
    (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)) (1 / 32) σ
  have hZ : eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cp p) := by
    have hs : (⟨Grad.shellEffectiveConductivity (Grad.shellSkewCoeffLaw P ν hκ), hσ⟩ :
        {s : ℝ // 0 < s}) = σ := Subtype.ext heff
    simpa only [hs] using hn.2.1
  have hL : Measurable L := block_inverse_ellipticity_measurable ν z ℓ m ∅ ∅ σ adjoint
  have hpoint (ω : ShellSequence d) : ‖L ω‖ ≤ K * Z ω := by
    change ‖blockInverseEllipticity ℓ σ _‖ ≤ _
    rw [block_inverse_ellipticity_orient ν z _ _ ℓ σ adjoint]
    unfold blockInverseEllipticity
    rw [lambdaSq_eq_ofAEEq (blocksetup_cutoff_family_translate hP m ν z ω)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg σ.2.le (inv_nonneg.mpr
      (lambdaSq_nonneg _ _ (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible]))))]
    exact blocksetup_cutoff_inverse_le_relative _ _ σ
  have H := (eLpNorm_mono_real hL.aestronglyMeasurable hpoint).trans
    (show eLpNorm (K • Z) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (K * Cp p) by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hK.le, ENNReal.ofReal_mul hK.le]
      exact mul_le_mul_right hZ _)
  exact ⟨H.trans_lt ENNReal.ofReal_lt_top, H⟩

end SpontaneousStochasticity.Blocksetup
