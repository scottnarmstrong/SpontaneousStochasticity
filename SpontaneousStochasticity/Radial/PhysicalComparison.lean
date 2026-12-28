module

public import SpontaneousStochasticity.Radial.Basic
public import SpontaneousStochasticity.Radial.Translation
public import SpontaneousStochasticity.Radial.WeakTranslation

/-! # The negative and potential estimates on an arbitrary translated cube -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open Algsuperdiff.Section4.Support ZeroTraceNegativeNorm
open scoped ENNReal

/-- The budget of §5.2 on the physical cube. The parent coefficient is given
in the centered coordinates of its translated triadic lattice. -/
@[expose] noncomputable def radialPhysicalBudget {d : ℕ} [NeZero d] (z : Vec d) (k : ℤ)
    (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
    (ν σ : ℝ) (w : H1Function (openCube z ((3 : ℝ) ^ k))) (g : Vec d → Vec d) : ℝ≥0∞ :=
  let r := (3 : ℝ) ^ k
  let E := ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube (originCube d k) (1 / 32)
    .infinity (.finite 2) (rootPointwiseCoeffFamily (originCube d k) a) (scalarMatrix σ))
  E * ((ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 (necasCubeMeasure z r)) +
    (1 + E ^ 2) * (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
        ((necasCubeMeasure z r).prod (volume.restrict (openCube z r)))

/-- The physical divergence load has the same fractional regularity after
translating the cube to the origin. -/
theorem radial_physical_load_centered {d : ℕ} (z : Vec d) (k : ℤ) (s : FractionalOrder)
    {g : Vec d → Vec d}
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z ((3 : ℝ) ^ k)))
    (hgs : MemLp (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2
      ((necasCubeMeasure z ((3 : ℝ) ^ k)).prod (volume.restrict (openCube z ((3 : ℝ) ^ k))))) :
    MemCubeEuclideanFullWsp (originCube d k) s FiniteLpExponent.two (fun x => g (x + z)) := by
  constructor
  · rw [FiniteLpExponent.two_exponent]
    exact hg.comp_measurePreserving (measurePreserving_add_openCube z k)
  · unfold MemCubeEuclideanWsp
    rw [FiniteLpExponent.two_exponent, ← radial_translate_gagliardo_kernel z s g]
    exact hgs.comp_measurePreserving (radial_translate_gagliardo_measure z k)

theorem radial_budget_centered_eq {d : ℕ} [NeZero d] (z : Vec d) (k : ℤ)
    (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k))) (ν σ : ℝ)
    (w : H1Function (openCube z ((3 : ℝ) ^ k))) (g : Vec d → Vec d)
    (hgs : MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
      ((necasCubeMeasure z ((3 : ℝ) ^ k)).prod (volume.restrict (openCube z ((3 : ℝ) ^ k))))) :
    radialComparisonBudget k a ν σ ((w.castDomain (openCube_eq_translateSet_originCube z k)).untranslate z)
      (fun x => g (x + z)) = radialPhysicalBudget z k a ν σ w g := by
  let μ := necasCubeMeasure z ((3 : ℝ) ^ k)
  have hs : MemLp (fun x => HilbertVec.ofVec (w.grad x)) 2 μ := by
    rw [memLp_piLp_iff]
    intro i
    rw [show μ = necasCubeMeasure z ((3 : ℝ) ^ k) from rfl,
      necas_cube_measure_eq_restrict _ (by positivity : 0 < (3 : ℝ) ^ k)]
    exact (w.grad_memL2 i).smul_measure ENNReal.ofReal_ne_top
  dsimp only [radialComparisonBudget, radialPhysicalBudget]
  rw [cubeEuclideanWspESeminorm, FiniteLpExponent.two_exponent, ← radial_translate_gagliardo_kernel z,
    eLpNorm_comp_measurePreserving hgs.aestronglyMeasurable (radial_translate_gagliardo_measure z k)]
  simp only [H1Function.untranslate_grad, H1Function.grad_castDomain]
  rw [show (fun x => HilbertVec.ofVec (w.grad (x + z))) =
      (fun x => HilbertVec.ofVec (w.grad x)) ∘ (MeasurableEquiv.addRight z) from rfl,
    eLpNorm_comp_measurePreserving hs.aestronglyMeasurable (measurePreserving_add_openCube z k)]

/-- The negative-norm and potential estimates share a constant on all
translated cubes. The scalar weak equation is in the physical coordinates
and carries the same load and trace. -/
theorem exists_radial_negative_and_basic (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) (k : ℤ)
      (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k))) (ν σ : ℝ),
      0 < ν → 0 < σ →
      (∀ᵐ x ∂normalizedCubeMeasure (originCube d k), symmPart (a.toCoeffField x) = scalarMatrix ν) →
      let r := (3 : ℝ) ^ k
      let Q := openCube z r
      let A : CoeffField d := fun x => a.toCoeffField (x - z)
      ∀ (g : Vec d → Vec d),
      MemLp (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z r) →
      MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
        ((necasCubeMeasure z r).prod (volume.restrict Q)) →
      ∀ w v : H1Function Q,
      IsDivFormWeakSolutionOn A Q w g →
      IsDivFormWeakSolutionOn (fun _ => scalarMatrix σ) Q v g →
      (∃ u : H10Function Q, u.toH1Function.toFun =ᵐ[volumeMeasureOn Q] fun x => w.toFun x - v.toFun x) →
      (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (-(1 / 8 : ℝ) * (k : ℝ))) *
          (ENNReal.ofReal σ * necasCubeMeanFreeDualENorm necasOrder z r (fun x => w.grad x - v.grad x) +
            necasCubeFullDualENorm necasOrder z r
              (fun x => matVecMul (A x) (w.grad x) - σ • v.grad x)) ≤
        C * radialPhysicalBudget z k a ν σ w g ∧
      (ENNReal.ofReal r)⁻¹ * eLpNorm (fun x => w.toFun x - v.toFun x) 2 (necasCubeMeasure z r) ≤
        C * radialPhysicalBudget z k a ν σ w g := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, hC₁, h₁⟩ := exists_radial_negative_centered d hd
  obtain ⟨C₂, hC₂, h₂⟩ := exists_radial_basic_centered d hd
  refine ⟨C₁ + C₂, ENNReal.add_lt_top.mpr ⟨hC₁, hC₂⟩, ?_⟩
  intro z k a ν σ hν hσ hsym r Q A g hg hgs w v hw hv htr
  let hQ := openCube_eq_translateSet_originCube z k
  let w₀ := (w.castDomain hQ).untranslate z
  let v₀ := (v.castDomain hQ).untranslate z
  let g₀ := fun x => g (x + z)
  have htrace : HasH10Difference (originCube d k) w₀ v₀ := radial_untranslate_sameTrace z k w v htr
  have hw₀ : IsForcedEquation (originCube d k) a w₀ g₀ := by
    have h := radial_untranslate_weak z k A w g hw
    change IsDivFormWeakSolutionOn (fun x => a.toCoeffField (x + z - z)) _ w₀ g₀ at h
    simpa only [add_sub_cancel_right, IsDivFormWeakSolutionOn, IsForcedEquation] using h
  have hv₀ : IsScalarForcedEquation (originCube d k) σ v₀ g₀ :=
    radial_untranslate_weak z k _ v g hv
  have hg₀ := radial_physical_load_centered z k ⟨3 / 8, by norm_num, by norm_num⟩ hg hgs
  have hb : radialComparisonBudget k a ν σ w₀ g₀ = radialPhysicalBudget z k a ν σ w g :=
    radial_budget_centered_eq z k a ν σ w g hgs
  have hnegative := h₁ k a ν σ hν hσ hsym g₀ hg₀ w₀ v₀ hw₀ hv₀ htrace
  have hbasic := h₂ k a ν σ hν hσ hsym g₀ hg₀ w₀ v₀ hw₀ hv₀ htrace
  rw [hb] at hnegative hbasic
  constructor
  · rw [(radial_translate_duals z r necasOrder (fun x => w.grad x - v.grad x)).1,
      (radial_translate_duals z r necasOrder (fun x => matVecMul (A x) (w.grad x) - σ • v.grad x)).2]
    have he (x : Vec d) : A (x + z) = a.toCoeffField x := by dsimp [A]; rw [add_sub_cancel_right]
    simp only [he]
    simp only [w₀, v₀, H1Function.untranslate_grad, H1Function.grad_castDomain] at hnegative
    exact hnegative.trans (mul_le_mul_left (le_add_right (le_refl C₁)) _)
  · have hm : AEMeasurable (fun x => w.toFun x - v.toFun x) (necasCubeMeasure z r) := by
      rw [necas_cube_measure_eq_restrict _ (by change 0 < (3 : ℝ) ^ k; positivity)]
      exact ((w.memL2.sub v.memL2).aestronglyMeasurable.smul_measure _).aemeasurable
    have hnorm := eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (measurePreserving_add_openCube z k)
      (p := 2)
    change eLpNorm (fun x => w.toFun (x + z) - v.toFun (x + z)) 2
      (normalizedCubeMeasure (originCube d k)) = _ at hnorm
    rw [← hnorm]
    simp only [w₀, v₀, H1Function.untranslate_toFun, H1Function.toFun_castDomain] at hbasic
    exact hbasic.trans (mul_le_mul_left (le_add_left (le_refl C₂)) _)

end SpontaneousStochasticity.Radial
