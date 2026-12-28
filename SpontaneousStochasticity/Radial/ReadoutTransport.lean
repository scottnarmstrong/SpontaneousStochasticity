module

public import SpontaneousStochasticity.Radial.MollificationTransport
public import SpontaneousStochasticity.Radial.FluxConvolution
public import SpontaneousStochasticity.Radial.WeakTranslation
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Physical-coordinate readouts of the centered radial estimates -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open SpontaneousStochasticity.ZeroTraceNegativeNorm
open scoped ENNReal Convolution

/-- The shifted integral of the physical flux agrees with the centered
coordinate integral used for the normalized pairing. -/
theorem radial_translate_flux_readout {d : ℕ} (z : Vec d) (m k : ℤ) (ζ : Vec d → ℝ)
    (hζ : Continuous ζ) (hcs : HasCompactSupport ζ) (σ : ℝ)
    (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
    (A : CoeffField d) (hA : ∀ x, a.toCoeffField x = A (x + z))
    (w : H1Function (openCube z ((3 : ℝ) ^ k))) :
    let hQ := openCube_eq_translateSet_originCube z k
    let w₀ := (w.castDomain hQ).untranslate z
    let F := fun x => HilbertVec.ofVec (matVecMul (A x - scalarMatrix σ) (w.grad x))
    (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (openCube z ((3 : ℝ) ^ k)).indicator F) z =
      HilbertVec.ofVec (fun i => ∫ x in openCubeSet (originCube d k),
        radialMollifier ζ m (-x) * matVecMul (a.toCoeffField x - scalarMatrix σ) (w₀.grad x) i) := by
  intro hQ w₀ F
  let S := originCube d k
  let f := fun x => matVecMul (A x - scalarMatrix σ) (w.grad x)
  have hF : MemVectorL2 (openCube z ((3 : ℝ) ^ k)) f := by
    have hF₀ : MemVectorL2 (openCubeSet S) (fun x => matVecMul
        (a.toCoeffField x - scalarMatrix σ) (w₀.grad x)) := by
      simp_rw [sub_matVecMul, matVecMul_scalarMatrix]
      exact (memVectorL2_matVecMul_pointwiseCoeffOn_flux S a w₀).sub (w₀.grad_memVectorL2.const_smul σ)
    have hp := measurePreserving_addRight_restrict_translateSet z (openCubeSet S)
    rw [← hQ] at hp
    have hmap := (MeasurableEquiv.addRight z).measurableEmbedding.memLp_map_measure_iff
      (g := f) (p := 2) (μ := volume.restrict (openCubeSet S))
    change (MemLp f 2 (Measure.map (fun x : Vec d => x + z) (volume.restrict (openCubeSet S)))) ↔ _ at hmap
    rw [hp.map_eq] at hmap
    apply hmap.mpr
    change MemVectorL2 (openCubeSet S) (fun x => f (x + z))
    simpa only [f, ← hA,
      w₀, H1Function.untranslate_grad, H1Function.grad_castDomain] using hF₀
  have hmeas : MeasurableSet (openCube z ((3 : ℝ) ^ k)) :=
    (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet
  change (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (openCube z ((3 : ℝ) ^ k)).indicator (fun x => HilbertVec.ofVec (f x))) z = _
  rw [radial_flux_convolution_eq z m hmeas ζ hζ hcs hF]
  congr 1
  funext i
  rw [hQ, ← setIntegral_comp_addRight_translateSet]
  simp only [show ∀ x : Vec d, z - (x + z) = -x by intro x; abel,
    f, ← hA, w₀, H1Function.untranslate_grad, H1Function.grad_castDomain]

/-- The two oscillations and the mollified-gradient norm have exactly the
same values on the physical and centered cubes. -/
theorem radial_translate_oscillation_readout {d : ℕ} (z : Vec d) (m k : ℤ)
    (ζ : Vec d → ℝ) (w : H1Function (openCube z ((3 : ℝ) ^ k))) :
    let Q := openCubeSet (originCube d k)
    let V := openCubeSet (originCube d (m + 2))
    let Vp := openCube z ((3 : ℝ) ^ (m + 2))
    let w₀ := (w.castDomain (openCube_eq_translateSet_originCube z k)).untranslate z
    let L := ContinuousLinearMap.lsmul ℝ ℝ
    let M₀ := radialMollifier ζ m ⋆[L, volume] Q.indicator w₀.toFun
    let M := radialMollifier ζ m ⋆[L, volume] (openCube z ((3 : ℝ) ^ k)).indicator w.toFun
    let μ := normalizedCubeMeasure (originCube d (m + 2))
    let μp := necasCubeMeasure z ((3 : ℝ) ^ (m + 2))
    eLpNorm (fun x => w₀.toFun x - M₀ x) 2 μ = eLpNorm (fun x => w.toFun x - M x) 2 μp ∧
      eLpNorm (fun x => w₀.toFun x - volumeAverage V w₀.toFun) 2 μ =
        eLpNorm (fun x => w.toFun x - volumeAverage Vp w.toFun) 2 μp ∧
      eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M₀ x) (basisVec i))) 2 μ =
        eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2 μp := by
  intro Q V Vp w₀ L M₀ M μ μp
  have hw (x : Vec d) : w₀.toFun x = w.toFun (x + z) := by
    simp only [w₀, H1Function.untranslate_toFun, H1Function.toFun_castDomain]
  have hM : (fun x => M (x + z)) = M₀ := by
    change (fun x => M (x + z)) = radialMollifier ζ m ⋆[L, volume] Q.indicator w₀.toFun
    rw [funext hw]
    exact radial_translate_mollification z m k ζ w.toFun
  have hDM (x : Vec d) : fderiv ℝ M₀ x = fderiv ℝ M (x + z) := by
    rw [← hM]
    exact fderiv_comp_add_right z
  have hmean : volumeAverage V w₀.toFun = volumeAverage Vp w.toFun := by
    rw [show Vp = translateSet z V from openCube_eq_translateSet_originCube z (m + 2),
      Book.Ch01.volumeAverage_translateSet_eq_comp_addRight, funext hw]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hw, ← congrFun hM]
    exact radial_translate_l2 z (m + 2) (fun x => w.toFun x - M x)
  · simp only [hw, hmean]
    exact radial_translate_l2 z (m + 2) (fun x => w.toFun x - volumeAverage Vp w.toFun)
  · simp only [hDM]
    exact radial_translate_l2 z (m + 2) (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i)))

end SpontaneousStochasticity.Radial
