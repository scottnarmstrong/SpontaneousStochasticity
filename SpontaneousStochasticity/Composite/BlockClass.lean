module

public import SpontaneousStochasticity.Composite.BlockReflection
public import SpontaneousStochasticity.Blocks.FieldClass
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.RestrictionIndependence
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Provider.Homogenization.InitialJLBoundIntegrability
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-! # Membership of the neutral and negative blocks in the field class -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.Blocks
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem unitCube_supNorm_bdd {f : Vec d → Mat d} (hf : Continuous f) :
    BddAbove (Set.range fun x : openCube (0 : Vec d) 1 => matrixOperatorNorm (f x.1)) := by
  let Q := openCube (0 : Vec d) 1
  have hK : IsCompact (closure Q) := by
    dsimp only [Q]
    rw [Classical.closure_openCube_eq_supClosedBall 0 (by norm_num)]
    exact isCompact_closedBall _ _
  refine (hK.image (ShellField.continuous_matrixOperatorNorm.comp hf)).bddAbove.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, subset_closure x.2, rfl⟩

private theorem band_cutoff_moment (hP : ShellLaw d gamma cstar P)
    (a c b : ℤ) (hac : a ≤ c) (hcb : c ≤ b) (flip : Bool) (p : ℝ) (hp : 1 ≤ p) :
    let omitted := if flip then ∅ else Finset.Ioc a c
    let flipIndices := if flip then Finset.Ioc a c else ∅
    MemLp (fun j => skewSupNorm (openCube (0 : Vec d) 1) (retainedShellSum b omitted flipIndices j))
      (ENNReal.ofReal p) P.toMeasure := by
  intro omitted flipIndices
  let Q := openCube (0 : Vec d) 1
  let : Nonempty Q := ⟨⟨0, by
    intro i _
    change (0 : ℝ) - 1 / 2 < 0 ∧ (0 : ℝ) < 0 + 1 / 2
    norm_num⟩⟩
  let F := fun j => skewSupNorm Q (retainedShellSum b omitted flipIndices j)
  let X := fun j => skewSupNorm Q (retainedShellSum b ∅ ∅ j)
  let Y := fun j => skewSupNorm Q (finiteShellIncrement j a c)
  let t := if flip then (2 : ℝ) else 1
  have ht : 0 ≤ t := by cases flip <;> norm_num [t]
  have hX : MemLp X (ENNReal.ofReal p) P.toMeasure := retainedShellSum_unitCube_memLp hP b p hp
  have hY : MemLp Y (ENNReal.ofReal p) P.toMeasure := finiteShellIncrement_unitCube_memLp hP a c hac p hp
  have hF : Measurable F := by
    have hm := retainedShellSum_measurable_realization (d := d) b omitted flipIndices
    simpa only [F, Q, zpow_zero] using skewSupNorm_measurable_of_continuous (0 : ℤ) (0 : Vec d)
      (fun j => (retainedShellSum b omitted flipIndices j).continuous)
      (fun x => (measurable_pi_apply x).comp hm)
  have hg : 0 < gamma := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.gamma_pos
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  refine (hX.add (hY.const_mul t)).mono hF.aestronglyMeasurable ?_
  filter_upwards [hreg] with j hj
  have hf0 : 0 ≤ F j := Real.iSup_nonneg fun _ => matrixOperatorNorm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hf0]
  refine le_trans ?_ (Real.le_norm_self _)
  apply ciSup_le
  intro x
  have hx := le_ciSup (unitCube_supNorm_bdd (retainedShellSum b ∅ ∅ j).continuous) x
  have hy := le_ciSup (unitCube_supNorm_bdd (continuous_finite_increment j a c)) x
  change matrixOperatorNorm (retainedShellSum b omitted flipIndices j x.1) ≤ X j + t * Y j
  rw [retainedShellSum_band_eq hg (⟨j, hj⟩ : OmegaReg d gamma) a c b hcb flip x.1,
    ← retainedShellSum_eq_abk_cutoff hg (j := ⟨j, hj⟩)]
  change matrixOperatorNorm (retainedShellSum b ∅ ∅ j x.1 - t • finiteShellIncrement j a c x.1) ≤ _
  refine (Provider.Homogenization.Internal.matrixOperatorNorm_sub_le_add' _ _).trans ?_
  rw [Provider.Stream.matrixOperatorNorm_smul_real, abs_of_nonneg ht]
  exact add_le_add hx (mul_le_mul_of_nonneg_left hy ht)

/-- A finite omitted band, or the same band with reversed signs, preserves
membership in the stationary skew-field class and the range of the upper cutoff. -/
theorem composite_band_isStationarySkewField (hP : ShellLaw d gamma cstar P)
    (a c b : ℤ) (hac : a ≤ c) (hcb : c ≤ b) (flip : Bool) :
    let omitted := if flip then ∅ else Finset.Ioc a c
    let flipIndices := if flip then Finset.Ioc a c else ∅
    IsStationarySkewField P (fun j x => retainedShellSum b omitted flipIndices j x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ b) := by
  intro omitted flipIndices
  refine ⟨retainedShellSum_measurable_realization b omitted flipIndices,
    fun j => (retainedShellSum b omitted flipIndices j).continuous,
    retainedShellSum_skew b omitted flipIndices,
    fun v j x => retainedShellSum_translate b omitted flipIndices j v x,
    fun p hp => MemLp.eLpNorm_lt_top (band_cutoff_moment hP a c b hac hcb flip p hp),
    retainedShellSum_law_negate hP b omitted flipIndices,
    retainedShellSum_law_rotate hP b omitted flipIndices, ?_⟩
  intro U V _ _ hsep
  exact retainedShellSum_restriction_indep hP b omitted flipIndices hsep

private theorem restrictionSigma_le_indexSigma (I : Set ℤ) :
    Shell.restrictionSigma (d := d) I Set.univ ≤ Cutoff.shellIndexSigma I := by
  rw [Shell.restrictionSigma_eq_iSup]
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun x => iSup_le fun _ => ?_
  exact ((ShellField.measurable_eval x).comp
    (Cutoff.measurable_shellCoordinate_shellIndexSigma hn)).comap_le

/-- The neutral skew field is measurable for exactly the retained shell indices. -/
theorem composite_neutralBlock_measurable (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) :
    let I : Set ℤ := {k | k ≤ m ∨ m + h₀ < k ∧ k ≤ m + h}
    @Measurable (ShellSequence d) (Vec d → Mat d) (Cutoff.shellIndexSigma I)
      MeasurableSpace.pi (fun j x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j x) := by
  intro I
  have hI : {k | k ≤ m + h ∧ k ∉ Finset.Ioc m (m + h₀)} = I := by
    ext k
    simp only [I, Set.mem_ofPred_eq, Finset.mem_Ioc]
    omega
  have hm := measurable_retainedShellSum (d := d) (m + h) (Finset.Ioc m (m + h₀)) ∅
  rw [hI] at hm
  let : MeasurableSpace (ShellSequence d) := Cutoff.shellIndexSigma I
  apply Measurable.of_eval
  intro x
  exact (continuous_eval_const x).measurable.comp
    (hm.mono (restrictionSigma_le_indexSigma I) le_rfl)

end SpontaneousStochasticity.Composite
