module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Regularity
import all SpontaneousStochasticity.Energy.TopMoments
import SpontaneousStochasticity.Fixed.IntegratedEnergy
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyChain

/-! # The real and extended local energies and the fixed-cutoff estimate -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Grad Interfaces.Fixed Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Provider.Regularity

theorem cube_finite (z : Vec d) (n : ℤ) : volume (cube z n) < ∞ := by
  rw [cube, Classical.volume_openCube_side z (by positivity)]
  exact ENNReal.ofReal_lt_top

theorem energy_nonneg (ν s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) :
    0 ≤ blockNormalizedEnergy ν s U g :=
  mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)

theorem energy_congr (ν s : ℝ) {U : Set (Vec d)} {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict U] g) :
    blockNormalizedEnergy ν s U f = blockNormalizedEnergy ν s U g := by
  unfold blockNormalizedEnergy normalizedL2On volumeAverage
  congr 3
  exact integral_congr_ae (h.mono fun x hx => congrArg (fun v => ‖HilbertVec.ofVec v‖ ^ 2) hx)

theorem gradient_mem (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (adj : Bool) (e z : Vec d) (n : ℤ) :
    ∀ᵐ ω ∂P.toMeasure, MemLp (HilbertVec.ofVec ∘ gradient hP ν r adj e ω)
      2 (volume.restrict (cube z n)) := by
  let : IsFiniteMeasure (volume.restrict (cube z n)) := isFiniteMeasure_restrict.mpr (cube_finite z n).ne
  let F := correction hP ν r adj e
  let G := fun ω => HilbertVec.ofVec e + F ω
  have hm : Measurable G := measurable_const.add (Lp.stronglyMeasurable F).measurable
  have hi : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have he (ω : ShellSequence d) : HilbertVec.ofVec ∘ gradient hP ν r adj e ω =
      shellRealization G ω := by
    funext x
    change HilbertVec.ofVec (e + (shellRealization F ω x).toVec) =
      HilbertVec.ofVec e + shellRealization F ω x
    exact (HilbertVec.ofVecL d).map_add e (shellRealization F ω x).toVec
  simp_rw [he]
  exact ae_memLp_two_shellRealization hP hm hi _

theorem energy_eq (ν s : ℝ) {z : Vec d} {n : ℤ} {g : Vec d → Vec d}
    (hg : MemLp (HilbertVec.ofVec ∘ g) 2 (volume.restrict (cube z n))) :
    energy ν s (cube z n) g = ENNReal.ofReal (blockNormalizedEnergy ν s (cube z n) g) := by
  have hv := (cube_domain z n).isOpen.measure_pos volume ⟨z, center_mem _ _⟩
  have hm := (hg.smul_measure (ENNReal.inv_ne_top.mpr hv.ne')).aestronglyMeasurable
  unfold energy spatialL2 blockNormalizedEnergy
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← eLpNorm_norm _ hm]
  exact congrArg (_ * ·) (eLpNormTwo_eq_ofReal_normalizedL2On hv.ne' (cube_finite z n).ne hg.norm)

/-- Proposition 4.10 gives more than the required 64th moment for each sign,
uniformly on all cubes at or above the cutoff. -/
theorem top_energy (hs : stationaryGradientsStmt) (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ B g : ℝ, 0 < B ∧ 0 < g ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ g →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (r n : ℤ), r ≤ n → ∀ (adj : Bool) (e z : Vec d),
    Book.Ch02.vecNorm e = 1 →
    Moment P 64 B (fun ω => blockNormalizedEnergy ν (effectiveDiffusivity P hP r ν)
      (cube z n) (gradient hP ν r adj e ω)) := by
  obtain ⟨g, hg, _, H⟩ := Fixed.fixedCutoffEnergyStmt_holds d cstar hc
  obtain ⟨C, hC, HC⟩ := H 128 (by norm_num)
  refine ⟨Real.sqrt C, g, Real.sqrt_pos.mpr hC, hg, ?_⟩
  intro γ hγ hsmall P hP ν r n hr adj e z he
  let s := effectiveDiffusivity P hP r ν
  let κ := fun (ω : ShellSequence d) x => Blocks.retainedShellSum r ∅ ∅ ω x
  let G : {M : MeasurableSpace (ShellSequence d) // M ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic r), shellIndexSigma_le_borel _⟩
  have hfield : isFixedCutoffField γ r r κ G := by
    refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
    funext ω x
    exact (one_smul ℝ _).symm
  have hv : vecNormSq e = 1 := by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he, one_pow]
  let F := correction hP ν r false e
  let Ft := correction hP ν r true e
  have hF := ((hs d γ cstar P hP r ν false).2 e).1
  have ht : IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft := by
    have htr : (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) = fun ω => coeff ν r true ω 0 := by
      funext ω
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        Blocks.retainedShellSum_skew r ∅ ∅ ω 0]
      rfl
    rw [htr]
    exact ((hs d γ cstar P hP r ν true).2 e).1
  have hpair := HC γ hγ hsmall P hP ν r r κ G hfield e z hv n hr F Ft hF ht
  have hνs : 0 ≤ ν.1 / s := div_nonneg ν.2.le s.2.le
  rw [ENNReal.ofReal_ofNat, ← eLpNorm_congr_ae
    (Energy.energy_sq_pair_eq_fixed hP ν.1 s hνs z n e F Ft)] at hpair
  have hm (W : ShellGradientL2 P) := Energy.block_normalized_energy_aestronglyMeasurable
    hP ν.1 s (cube z n) (cube_finite z n) e W
  let D := fun W ω => blockNormalizedEnergy ν s (cube z n) (blockGradientRealization (P := P) e W ω)
  unfold Moment
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : ENNReal.ofReal 64 ≤ 256)).trans ?_
  cases adj
  · exact (Energy.block_top_energy_of_square_sum _ (D F) (D Ft) (hm F) hC.le hpair).2
  · exact (Energy.block_top_energy_of_square_sum _ (D Ft) (D F) (hm Ft) hC.le
      (by simpa only [add_comm] using hpair)).2

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
