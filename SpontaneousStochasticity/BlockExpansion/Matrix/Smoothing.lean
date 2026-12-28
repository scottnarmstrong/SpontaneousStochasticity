module

public import SpontaneousStochasticity.BlockExpansion.Matrix.Defect
import SpontaneousStochasticity.Radial.Oscillation
import SpontaneousStochasticity.Radial.OscillationMean
import SpontaneousStochasticity.Radial.Laplace
import SpontaneousStochasticity.BlockDuality.OpenCube
import SpontaneousStochasticity.Energy.MollifiedReadout
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms

/-! # Mollification and oscillation after subtracting the affine slope -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Homogenization.Book.Ch03.ABK26 Radial
open scoped Convolution

variable {ζ : Vec d → ℝ}

theorem smooth_full (hζ : IsKernel ζ) (m : ℤ) (g : Vec d → Vec d) (x : Vec d) :
    smooth ζ m g x = ∫ y, radialMollifier ζ m (x-y) • HilbertVec.ofVec (g y) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  suffices radialMollifier ζ m (x-y) = 0 by rw [this, zero_smul]
  by_contra hn
  have hs := (Energy.block_mollifier_origin_support m hζ.1 hζ.2.1 hζ.2.2.2.2.1).2.2
  have ht : y-x ∈ cube (0 : Vec d) m :=
    hs (subset_tsupport (fun z => radialMollifier ζ m (-z)) (show radialMollifier ζ m (-(y-x)) ≠ 0 by rwa [neg_sub]))
  apply hy
  rw [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_eq_norm]
  rwa [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right] at ht

theorem cube_norm (j : ℤ) :
    normalizedCubeMeasure (originCube d j) = normalizedVolumeMeasureOn (cube (0 : Vec d) j) := by
  rw [cube, BlockDuality.block_openCube_origin, ← normalizedVolumeMeasureOn_cubeSet,
    normalizedVolumeMeasureOn_def, normalizedVolumeMeasureOn_def,
    volume_openCubeSet_eq_volume_cubeSet, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]

noncomputable abbrev moll (ζ : Vec d → ℝ) (m : ℤ) (U : Set (Vec d)) (f : Vec d → ℝ) :=
  radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator f

private theorem zero_wsp (Q : TriadicCube d) :
    let t : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    MemCubeEuclideanFullWsp Q t FiniteLpExponent.two (0 : Vec d → Vec d) ∧
    cubeEuclideanWspESeminorm Q t FiniteLpExponent.two (0 : Vec d → Vec d) = 0 := by
  intro t
  have hz : cubeEuclideanWspKernel t FiniteLpExponent.two (0 : Vec d → Vec d) = 0 := by
    funext p
    simp [cubeEuclideanWspKernel_apply]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have heq : (fun _ : Vec d => HilbertVec.ofVec (0 : Vec d)) = 0 := by
      funext x
      exact WithLp.toLp_zero 2
    change MemLp (fun _ : Vec d => HilbertVec.ofVec (0 : Vec d)) _ _
    rw [heq]
    exact MemLp.zero
  · unfold MemCubeEuclideanWsp
    rw [hz]
    exact MemLp.zero
  · unfold cubeEuclideanWspESeminorm
    rw [hz, eLpNorm_zero]

/-- Lemma 4.12 with zero load on the cube three scales above the cutoff. -/
theorem smoothing_error (hd : 2 ≤ d) (hζ : IsKernel ζ) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (ν s : Set.Ioi (0 : ℝ)) (m : ℤ)
      (b : Bool) (ω : ShellSequence d),
      let Q := cube (0 : Vec d) (m+3)
      ∀ w : H1Function Q, IsDivFormWeakSolutionOn (coeff ν m b ω) Q w 0 →
      ENNReal.ofReal ((3 : ℝ) ^ (-m)) * spatialL2 (cube (0 : Vec d) (m+2))
        (fun x => w.toFun x - moll ζ m Q w.toFun x) ≤
        ENNReal.ofReal (C * |err ν s m (m+3) b ω|) * energy ν s Q w.grad := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨hc,hs,hn,hr,hz,hi⟩ := hζ
  have hz' (x : Vec d) (hx : (1 / 2 : ℝ) ≤ euclideanNorm x) : ζ x = 0 := by
    by_contra h
    exact (not_lt_of_ge hx) (hz (subset_tsupport ζ h))
  obtain ⟨C,hC,H⟩ := exists_radial_oscillation_centered d hd ζ hc.continuous hs hn
    (fun {_ _} h => hr h) hz' hi
  refine ⟨C.toReal+1, by positivity, ?_⟩
  intro ν s m b ω
  dsimp only
  rw [show cube (0 : Vec d) (m+3) = openCubeSet (originCube d (m+3)) from
    BlockDuality.block_openCube_origin _]
  intro w hw
  let Q := originCube d (m+3)
  let a := centeredFamily ν m 0 b ω
  have hsym : ∀ᵐ x ∂normalizedCubeMeasure Q,
      symmPart ((a.coeffOn Q).toCoeffField x) = scalarMatrix ν.1 :=
    Filter.Eventually.of_forall fun x => by
      rw [family_apply]; exact coeff_symm ν m b ω x
  have hw' : IsForcedEquation Q (a.coeffOn Q) w 0 := by
    intro t
    simp only [a, family_apply]
    exact hw t
  have hrep := radial_forced_replacement_spec Q s.2 w
    (show MemVectorL2 (openCubeSet Q) (0 : Vec d → Vec d) from MemLp.zero)
  have he := H m (a.coeffOn Q) ν s ν.2 s.2 hsym 0 (zero_wsp Q).1 w _ hw' hrep.2 hrep.1
  have hnQ : normalizedCubeMeasure Q = normalizedVolumeMeasureOn (openCubeSet Q) := by
    rw [← normalizedVolumeMeasureOn_cubeSet, normalizedVolumeMeasureOn_def,
      normalizedVolumeMeasureOn_def, volume_openCubeSet_eq_volume_cubeSet,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  unfold radialComparisonBudget at he
  dsimp only at he
  rw [(zero_wsp Q).2, mul_zero, add_zero, root_error, hnQ, cube_norm] at he
  rw [zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity)]
  refine he.trans ?_
  have hC' : C ≤ ENNReal.ofReal (C.toReal + 1) :=
    (ENNReal.ofReal_toReal hC.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  unfold energy
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (div_nonneg ν.2.le s.2.le)
    (by norm_num), ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal + 1), ← mul_assoc C]
  exact mul_le_mul_left (mul_le_mul' hC' (ENNReal.ofReal_le_ofReal (le_abs_self _))) _

private theorem mean_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (w u : H1Function (cube (0 : Vec d) (m+2))),
      let V := cube (0 : Vec d) (m+2)
      let r := ENNReal.ofReal ((3 : ℝ) ^ (-m))
      r * spatialL2 V (fun x => w.toFun x - volumeAverage V w.toFun) ≤
      2 * (r * spatialL2 V (fun x => w.toFun x - u.toFun x)) +
        ENNReal.ofReal C * spatialL2 V (HilbertVec.ofVec ∘ u.grad) := by
  obtain ⟨C,hC,H⟩ := exists_radial_oscillation_mean d
  refine ⟨9*(C.toReal+1), by positivity, fun m => ?_⟩
  have hh := H (m+2)
  dsimp only at hh
  rw [cube_norm, ← BlockDuality.block_openCube_origin] at hh
  intro w u V r
  refine (mul_le_mul_right (hh w u) r).trans ?_
  rw [mul_add, mul_left_comm r 2, ← mul_assoc r, mul_left_comm r C, mul_comm C]
  have hr : r * ENNReal.ofReal ((3 : ℝ) ^ (m+2)) = 9 := by
    dsimp only [r]
    rw [← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      show -m + (m+2) = 2 by omega]
    norm_num
  rw [hr, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat]
  have hc : C ≤ ENNReal.ofReal (C.toReal+1) :=
    (ENNReal.ofReal_toReal hC.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right hc _) _)

private theorem grad_moll {m : ℤ} (hζ : IsKernel ζ)
    (w : H1Function (cube (0 : Vec d) (m+3))) (g : Vec d → Vec d)
    (hg : w.grad =ᵐ[volume.restrict (cube (0 : Vec d) (m+3))] g)
    {x : Vec d} (hx : x ∈ cube (0 : Vec d) (m+2)) :
    let M := moll ζ m (cube (0 : Vec d) (m+3)) w.toFun
    HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i)) = smooth ζ m g x := by
  intro M
  refine (Energy.block_mollified_gradient_readout m hζ.1 hζ.2.1 hζ.2.2.2.2.1 w x hx).trans ?_
  rw [smooth_full hζ]
  apply integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hg] with z hz
  by_cases h : radialMollifier ζ m (x-z) = 0
  · rw [h, zero_smul, zero_smul]
  · have hm := Energy.block_mollifier_buffered_support m hζ.2.2.2.2.1 hx
      (subset_tsupport (fun t => radialMollifier ζ m (x-t)) h)
    rw [hz hm]

/-- Apply the mean-zero Poincaré inequality to the mollification minus the
affine datum. The remaining errors are the two approximation errors in Proposition 5.3. -/
theorem oscillation_difference (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {ζ : Vec d → ℝ}, IsKernel ζ → ∀ (m : ℤ),
      let Q := cube (0 : Vec d) (m+3)
      let V := cube (0 : Vec d) (m+2)
      let r := ENNReal.ofReal ((3 : ℝ) ^ (-m))
      ∀ (w : H1Function Q) (v u l : H1Function V) (e : Vec d) (g : Vec d → Vec d),
        v.toFun = w.toFun → w.grad =ᵐ[volume.restrict Q] g →
        (∀ x, l.toFun x = vecDot e x) → (∀ x, l.grad x = e) →
        let f := (v-u).toFun
        r * spatialL2 V (fun x => f x - volumeAverage V f) ≤
          2 * (r * spatialL2 V (fun x => w.toFun x - moll ζ m Q w.toFun x) +
            r * spatialL2 V (fun x => u.toFun x - vecDot e x)) +
          ENNReal.ofReal C * spatialL2 V (fun x => smooth ζ m g x - HilbertVec.ofVec e) := by
  obtain ⟨C,hC,H⟩ := mean_bound d
  refine ⟨C,hC,?_⟩
  intro ζ hζ m Q V r w v u l e g hv hg hl hl' f
  let M := moll ζ m Q w.toFun
  have hc : ContDiff ℝ 1 M := (radial_mollification_contDiff m
    (Resolvent.killed_openCube_domain 0 _).isOpen.measurableSet w ζ hζ.1 hζ.2.1).of_le (by simp)
  let hV := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (m+2))
  let p := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hV hc
  refine (H m (v-u) (p-l)).trans (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _))
  · have he : (fun x => (v-u).toFun x - (p-l).toFun x) =
        (fun x => w.toFun x - M x) - (fun x => u.toFun x - vecDot e x) := by
      funext x
      have hp : p.toFun x = M x := rfl
      simp only [H1Function.sub_toFun, hv, hl, hp, Pi.sub_apply]
      ring
    rw [he, ← mul_add]
    exact mul_le_mul_right (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _
  · apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [Measure.ae_smul_measure (ae_restrict_mem hV.isOpen.measurableSet) (volume V)⁻¹]
      with x hx
    have hp : HilbertVec.ofVec (p.grad x) = smooth ζ m g x := grad_moll hζ w g hg hx
    rw [← hp]
    simp only [Function.comp_apply, H1Function.sub_grad, hl']
    rfl

end SpontaneousStochasticity.BlockExpansion.Matrix
