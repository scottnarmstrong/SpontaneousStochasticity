module

public import SpontaneousStochasticity.LocalBlock.HarmonicComparison
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Radial.PhysicalLaplace
import SpontaneousStochasticity.Energy.AverageMoment

/-! # The same-trace comparison on the physical parent cube -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open FractionalNecas ZeroTraceNegativeNorm
open scoped ENNReal

private theorem localBlock_centeredGradientNorm {d : ℕ} (j : ℤ) (z : Vec d)
    (w : H1Function (openCube z ((3 : ℝ) ^ j))) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    let Q := originCube d j
    let w₀ := (w.castDomain (openCube_eq_translateSet_originCube z j)).untranslate z
    (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun y => HilbertVec.ofVec (w₀.grad y)) 2 (normalizedCubeMeasure Q) =
      ENNReal.ofReal (Interfaces.Common.blockNormalizedEnergy ν σ
        (openCube z ((3 : ℝ) ^ j)) w.grad) := by
  intro Q w₀
  let μ := necasCubeMeasure z ((3 : ℝ) ^ j)
  have hg : MemLp (fun x => HilbertVec.ofVec (w.grad x)) 2 μ := by
    change MemLp _ 2 (necasCubeMeasure z ((3 : ℝ) ^ j))
    rw [necas_cube_measure_eq_restrict z (by positivity)]
    exact ((HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp' w.grad_memVectorL2).smul_measure
      ENNReal.ofReal_ne_top
  have he := Energy.block_normalizedL2On_eq_eLpNorm z (by positivity : 0 < (3 : ℝ) ^ j) hg
  have hmap := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hg.aestronglyMeasurable
    (measurePreserving_add_openCube z j)
  change eLpNorm (fun x => HilbertVec.ofVec (w.grad (x + z))) 2 (normalizedCubeMeasure Q) = _ at hmap
  simp only [w₀, H1Function.untranslate_grad, H1Function.grad_castDomain]
  rw [hmap, ← he, ENNReal.ofReal_rpow_of_nonneg (div_nonneg hν.le hσ.le) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

private theorem localBlock_radialBudget_le {d : ℕ} [NeZero d] (j : ℤ)
    (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d j)))
    (ν σ δ K B : ℝ) (hσ : 0 < σ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (w : H1Function (openCubeSet (originCube d j))) (g : Vec d → Vec d)
    (hdef : Book.Ch02.HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily (originCube d j) a) (scalarMatrix σ) ≤ δ)
    (hE : (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 (normalizedCubeMeasure (originCube d j)) ≤
      ENNReal.ofReal K)
    (hload : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) *
      cubeEuclideanWspESeminorm (originCube d j) ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two g ≤
      ENNReal.ofReal B) :
    Radial.radialComparisonBudget j a ν σ w g ≤ ENNReal.ofReal (δ * K + 2 * B) := by
  let Q := originCube d j
  let E := ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q a) (scalarMatrix σ))
  have he : E ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hdef
  have he₁ : E ≤ 1 := he.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ₁)
  have hmult : 1 + E ^ (2 : ℕ) ≤ 2 := by
    simpa only [one_pow, one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ≥0∞))
      (pow_le_pow_left' he₁ 2)
  have hEq : (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) =
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) := by
    rw [← ENNReal.ofReal_inv_of_pos hσ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
  let D := (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
    eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 (normalizedCubeMeasure Q)
  let F := cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two g
  change E * D + ((1 + E ^ (2 : ℕ)) * (ENNReal.ofReal σ)⁻¹) *
    ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * F ≤ _
  rw [mul_assoc (1 + E ^ (2 : ℕ)), mul_assoc (1 + E ^ (2 : ℕ)), hEq]
  refine (add_le_add (mul_le_mul' he hE) (mul_le_mul' hmult hload)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg hδ hK) (by positivity)]

/-- A translated good parent admits the same-trace harmonic replacement
with the normalized error (C(delta K+2B)). Here (K) is the
normalized energy and (B) the normalized fractional load. -/
theorem localBlock_physicalHarmonicComparison (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (z : Vec d)
      (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d j)))
      (ν σ δ K B : ℝ), 0 < ν → 0 < σ → 0 ≤ δ → δ ≤ 1 → 0 ≤ K → 0 ≤ B →
      let Q := originCube d j
      let U := openCube z ((3 : ℝ) ^ j)
      let A : CoeffField d := fun x => a.toCoeffField (x - z)
      (∀ᵐ x ∂normalizedCubeMeasure Q, symmPart (a.toCoeffField x) = scalarMatrix ν) →
      Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
        (rootPointwiseCoeffFamily Q a) (scalarMatrix σ) ≤ δ →
      ∀ (w : H1Function U) (g : Vec d → Vec d),
        IsDivFormWeakSolutionOn A U w g →
        Interfaces.Common.blockNormalizedEnergy ν σ U w.grad ≤ K →
        MemCubeEuclideanFullWsp Q ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
          (fun x => g (x + z)) →
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) *
          cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
            (fun x => g (x + z)) ≤ ENNReal.ofReal B →
        ∃ v : H1Function U, IsWeaklyHarmonicOn U v ∧
          (∃ η : H10Function U, η.toH1Function.toFun =ᵐ[volumeMeasureOn U]
            fun x => w.toFun x - v.toFun x) ∧
          ((3 : ℝ) ^ j)⁻¹ * normalizedL2On U (fun x => w.toFun x - v.toFun x) ≤ C * (δ * K + 2 * B) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := localBlock_compare_harmonicReplacement d hd
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro j z a ν σ δ K B hν hσ hδ hδ₁ hK hB Q U A hsym hdef w g hw henergy hg hload
  let hQ := openCube_eq_translateSet_originCube z j
  let w₀ := (w.castDomain hQ).untranslate z
  let g₀ := fun x => g (x + z)
  let v₀ := forcedReplacement (Q := Q) (scalarComparator (d := d) (show (0 : ℝ) < 1 by norm_num))
    w₀ (show MemVectorL2 (openCubeSet Q) (0 : Vec d → Vec d) from MemLp.zero)
  let v := (v₀.translate z).castDomain hQ.symm
  have hv := (Radial.radial_harmonic_replacement_spec Q w₀).2
  refine ⟨v, ?_, ?_, ?_⟩
  · intro t
    let t₀ := (t.castDomain hQ).untranslate z
    have hh := hv t₀
    change (∫ x in U, _) = _
    rw [congrArg volume.restrict hQ, ← setIntegral_comp_addRight_translateSet]
    simp only [v, H1Function.grad_castDomain, H1Function.translate_grad, add_sub_cancel_right]
    simpa only [t₀, H10Function.untranslate_toH1Function, H1Function.untranslate_grad,
      H10Function.castDomain_toH1Function_grad] using hh
  · let τ := scalarComparator (d := d) (show (0 : ℝ) < 1 by norm_num)
    let hzero : MemVectorL2 (openCubeSet Q) (0 : Vec d → Vec d) := MemLp.zero
    let η₀ := dirichletCorrector τ w₀ hzero
    refine ⟨(η₀.translate z).castDomain hQ.symm, Filter.Eventually.of_forall fun x => ?_⟩
    simp only [H10Function.castDomain_toH1Function_toFun, H10Function.translate_toH1Function,
      H1Function.translate_toFun]
    rw [show v.toFun x = v₀.toFun (x - z) by simp only [v, H1Function.toFun_castDomain, H1Function.translate_toFun],
      show w.toFun x = w₀.toFun (x - z) by
        simp only [w₀, H1Function.untranslate_toFun, H1Function.toFun_castDomain, sub_add_cancel]]
    exact dirichletCorrector_toFun_eq_sub τ w₀ hzero _
  have hw₀ : IsForcedEquation Q a w₀ g₀ := by
    have hh := Radial.radial_untranslate_weak z j A w g hw
    change IsDivFormWeakSolutionOn (fun x => a.toCoeffField (x + z - z)) (openCubeSet Q) w₀ g₀ at hh
    simpa only [add_sub_cancel_right, IsDivFormWeakSolutionOn, IsForcedEquation] using hh
  have hE := (localBlock_centeredGradientNorm j z w hν hσ).trans_le
    (ENNReal.ofReal_le_ofReal henergy)
  have hbud := localBlock_radialBudget_le j a ν σ δ K B hσ hδ hδ₁ hK hB w₀ g₀ hdef hE hload
  have hh := (h j a ν σ hν hσ hsym g₀ w₀ hg hw₀).trans (mul_le_mul_right hbud C)
  let μ := necasCubeMeasure z ((3 : ℝ) ^ j)
  have hmem : MemLp (fun x => w.toFun x - v.toFun x) 2 μ := by
    change MemLp _ 2 (necasCubeMeasure z ((3 : ℝ) ^ j))
    rw [necas_cube_measure_eq_restrict z (by positivity)]
    exact (w.memL2.sub v.memL2).smul_measure ENNReal.ofReal_ne_top
  have hmap := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hmem.aestronglyMeasurable
    (measurePreserving_add_openCube z j)
  change eLpNorm (fun x => w.toFun (x + z) - v.toFun (x + z)) 2 (normalizedCubeMeasure Q) = _ at hmap
  have hvval (x : Vec d) : v.toFun (x + z) = v₀.toFun x := by
    simp only [v, H1Function.toFun_castDomain, H1Function.translate_toFun, add_sub_cancel_right]
  simp only [hvval] at hmap
  have hnorm := Energy.block_normalizedL2On_eq_eLpNorm z (by positivity : 0 < (3 : ℝ) ^ j) hmem
  simp only [Real.norm_eq_abs, normalizedL2On, sq_abs] at hnorm
  have hrel : eLpNorm (fun x => w₀.toFun x - v₀.toFun x) 2 (normalizedCubeMeasure Q) =
      ENNReal.ofReal (normalizedL2On U (fun x => w.toFun x - v.toFun x)) := by
    simpa only [w₀, H1Function.untranslate_toFun, H1Function.toFun_castDomain, normalizedL2On]
      using hmap.trans hnorm.symm
  change (ENNReal.ofReal ((3 : ℝ) ^ j))⁻¹ *
    eLpNorm (fun x => w₀.toFun x - v₀.toFun x) 2 (normalizedCubeMeasure Q) ≤ _ at hh
  rw [hrel, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

end SpontaneousStochasticity.LocalBlock
