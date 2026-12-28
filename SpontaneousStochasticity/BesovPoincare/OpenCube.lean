module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
public import Homogenization.Sobolev.H1.Definitions
import Algsuperdiff.Section4.Provider.ExcessDecay.NegNormToL2
import Homogenization.Sobolev.PotentialSolenoidalCubeBridge

/-!
# Negative Besov Poincaré on open triadic cubes

The gradient seminorm is the Euclidean block-average `q = 2` seminorm
with the factor `3 ^ (-σ * j)` already included. Its finite square sums
are taken over every depth cutoff. Translating the field to the centered
cube translates the entire descendant partition along with it.
-/

public section

namespace SpontaneousStochasticity.BesovPoincare

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support (normalizedL2On)
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ}

private theorem openCube_eq_translate_origin (z : Vec d) (j : ℤ) :
    openCube z ((3 : ℝ) ^ j) = translateSet z (openCubeSet (originCube d j)) := by
  ext x
  rw [mem_translateSet_iff_sub_mem, mem_openCubeSet_originCube_iff]
  change (∀ i ∈ Set.univ, x i ∈ Set.Ioo (z i - (3 : ℝ) ^ j / 2) (z i + (3 : ℝ) ^ j / 2)) ↔ _
  simp only [Set.mem_univ, true_implies, Set.mem_Ioo, Pi.sub_apply]
  constructor <;> intro hx i <;> obtain ⟨hl, hu⟩ := hx i <;>
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem triadicCube_coe_eq_openCube (M : ℕ+) :
    (↑(triadicCube d M) : Set (Vec d)) = openCube 0 ((3 : ℝ) ^ (M.val : ℤ)) := by
  change openCube 0 ((3 : ℝ) ^ M.val) = _
  rw [zpow_natCast]

private theorem normalizedL2On_origin_eq_cubeLpNorm (j : ℤ) (f : Vec d → ℝ)
    (hf : MemLp f 2 (normalizedCubeMeasure (originCube d j))) :
    normalizedL2On (openCubeSet (originCube d j)) f =
      cubeLpNorm (originCube d j) 2 f := by
  unfold normalizedL2On
  have h := Book.Ch03.normalizedL2SqOnSet_openCubeSet_eq_cubeLpNorm_two_sq
    (originCube d j) f hf
  change volumeAverage (openCubeSet (originCube d j)) (fun x => f x ^ (2 : ℕ)) = _ at h
  rw [h, Real.sqrt_sq (cubeLpNorm_nonneg _ _ _)]

private theorem origin_mean_eq (z : Vec d) (j : ℤ) (f : Vec d → ℝ) :
    volumeAverage (openCube z ((3 : ℝ) ^ j)) f =
      cubeAverage (originCube d j) (fun x => f (x + z)) := by
  rw [openCube_eq_translate_origin, Book.Ch01.volumeAverage_translateSet_eq_comp_addRight,
    cubeAverage, volumeAverage, volume_openCubeSet_toReal,
    setIntegral_cubeSet_eq_setIntegral_openCubeSet]

private theorem normalizedL2On_openCube_eq (z : Vec d) (j : ℤ) (f : Vec d → ℝ) :
    normalizedL2On (openCube z ((3 : ℝ) ^ j)) f =
      normalizedL2On (openCubeSet (originCube d j)) (fun x => f (x + z)) := by
  rw [openCube_eq_translate_origin, normalizedL2On, normalizedL2On,
    Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]

private theorem origin_oscillation_eq (z : Vec d) (j : ℤ) (f : Vec d → ℝ)
    (hf : MemLp (fun x => f (x + z)) 2 (normalizedCubeMeasure (originCube d j))) :
    normalizedL2On (openCube z ((3 : ℝ) ^ j))
        (fun x => f x - volumeAverage (openCube z ((3 : ℝ) ^ j)) f) =
      cubeLpNorm (originCube d j) 2 (cubeFluctuation (originCube d j) (fun x => f (x + z))) := by
  rw [origin_mean_eq, openCube_eq_translate_origin, normalizedL2On,
    Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
  exact normalizedL2On_origin_eq_cubeLpNorm j _ (hf.sub (memLp_const _))

private theorem origin_scaleWeight_one (j : ℤ) :
    cubeBesovScaleWeight 1 (originCube d j) = (3 : ℝ) ^ (-j) := by
  rw [cubeBesovScaleWeight, cubeScaleFactor_originCube, Real.rpow_neg (by positivity),
    Real.rpow_one, zpow_neg]

private theorem centered_estimate [NeZero d] (Q : Homogenization.TriadicCube d)
    (u : H1Function (openCubeSet Q)) {σ : ℝ} (hσ : 0 < σ) (hσhalf : σ ≤ 1 / 2) :
    cubeBesovScaleWeight 1 Q * cubeLpNorm Q 2 (cubeFluctuation Q u.toFun) ≤
      (fullVectorPoincareCubeConstant (originCube d 0) * (3 : ℝ) ^ ((d : ℝ) + 1) *
        ((d : ℝ) * 2)) * cubeBesovNegativeVectorSeminormTwo Q σ u.grad := by
  have h := Book.Ch03.cubeBesovScaleWeight_one_mul_cubeLpNorm_fluctuation_le_grad_negativeBesovTwo
    Q (t := σ / 2) u (by linarith only [hσ]) (by linarith only [hσhalf])
  rw [show 2 * (σ / 2) = σ by ring] at h
  have hgap := negNormSqrtFactor_le_two (s := 2 * σ) (by linarith only [hσhalf])
  rw [show 2 * σ / 4 = σ / 2 by ring] at hgap
  have hgrad : MemLp u.grad 2 (normalizedCubeMeasure Q) :=
    MemLp.of_eval (fun i => u.grad_memL2_normalizedCubeMeasure i)
  have hN := cubeBesovNegativeVectorSeminormTwo_nonneg_of_memLp Q hσ u.grad hgrad
  have hc : fullVectorPoincareCubeConstant Q =
      fullVectorPoincareCubeConstant (originCube d 0) := by
    rw [fullVectorPoincareCubeConstant_eq_dimensionConstant,
      fullVectorPoincareCubeConstant_eq_dimensionConstant]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hN)
  change fullVectorPoincareCubeConstant Q * _ * _ ≤ _
  rw [hc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap (by positivity))
    (mul_nonneg (fullVectorPoincareCubeConstant_nonneg _) (by positivity))

/-- The top-depth negative Besov Poincaré estimate for a cube of arbitrary
center and integer scale. -/
theorem besov_poincare_openCube [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (σ : ℝ), 0 < σ → σ ≤ 1 / 2 →
      ∀ u : H1Function (openCube z ((3 : ℝ) ^ j)),
        (3 : ℝ) ^ (-j) * normalizedL2On (openCube z ((3 : ℝ) ^ j))
          (fun x => u x - volumeAverage (openCube z ((3 : ℝ) ^ j)) u.toFun) ≤
        C * cubeBesovNegativeVectorSeminormTwo (originCube d j) σ (fun x => u.grad (x + z)) := by
  let K := fullVectorPoincareCubeConstant (originCube d 0) * (3 : ℝ) ^ ((d : ℝ) + 1) *
    ((d : ℝ) * 2)
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro z j σ hσ hσhalf u
  let Q := originCube d j
  let v : H1Function (openCubeSet Q) :=
    (u.castDomain (openCube_eq_translate_origin z j)).untranslate z
  have hv : v.toFun = fun x => u.toFun (x + z) := by
    funext x
    simp only [v, H1Function.untranslate_toFun, H1Function.toFun_castDomain]
  have hg : v.grad = fun x => u.grad (x + z) := by
    funext x
    simp only [v, H1Function.untranslate_grad, H1Function.grad_castDomain]
  have hf := v.memL2_normalizedCubeMeasure
  rw [hv] at hf
  have h := centered_estimate Q v hσ hσhalf
  rw [hv, hg, origin_scaleWeight_one, ← origin_oscillation_eq z j u.toFun hf] at h
  have hgrad : MemLp v.grad 2 (normalizedCubeMeasure Q) :=
    MemLp.of_eval (fun i => v.grad_memL2_normalizedCubeMeasure i)
  have hN := cubeBesovNegativeVectorSeminormTwo_nonneg_of_memLp Q hσ v.grad hgrad
  rw [hg] at hN
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) hN)

/-- The zero-trace version on a translated cube controls the full normalized
`L²` norm, with the same range of negative orders. -/
theorem besov_poincare_h10_openCube [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (σ : ℝ), 0 < σ → σ ≤ 1 / 2 →
      ∀ u : H10Function (openCube z ((3 : ℝ) ^ j)),
        (3 : ℝ) ^ (-j) * normalizedL2On (openCube z ((3 : ℝ) ^ j)) u.toH1Function.toFun ≤
        C * cubeBesovNegativeVectorSeminormTwo (originCube d j) σ
          (fun x => u.toH1Function.grad (x + z)) := by
  refine ⟨2 * negNormBaseConst d, mul_pos two_pos (negNormBaseConst_pos d), ?_⟩
  intro z j σ hσ hσhalf u
  let Q := originCube d j
  let v : H10Function (openCubeSet Q) :=
    H10Function.untranslate z (u.castDomain (openCube_eq_translate_origin z j))
  have hv : v.toH1Function.toFun = fun x => u.toH1Function.toFun (x + z) := by
    funext x
    simp only [v, H10Function.untranslate_toH1Function, H1Function.untranslate_toFun,
      H10Function.castDomain_toH1Function_toFun]
  have hg : v.toH1Function.grad = fun x => u.toH1Function.grad (x + z) := by
    funext x
    simp only [v, H10Function.untranslate_toH1Function, H1Function.untranslate_grad,
      H10Function.castDomain_toH1Function_grad]
  have h := cubeLpNorm_h10_le_negativeBesov_quarter Q v.toCubeSet (s := 2 * σ)
    (by linarith only [hσ]) (by linarith only [hσhalf])
  rw [H10Function.toCubeSet_toH1Function_toFun, H10Function.toCubeSet_toH1Function_grad,
    origin_scaleWeight_one, show 2 * σ / 2 = σ by ring] at h
  rw [normalizedL2On_openCube_eq]
  have hn := normalizedL2On_origin_eq_cubeLpNorm j _ v.toH1Function.memL2_normalizedCubeMeasure
  rw [hv, hg] at h
  rw [hv] at hn
  change (3 : ℝ) ^ (-j) * normalizedL2On (openCubeSet Q)
      (fun x => u.toH1Function.toFun (x + z)) ≤ _
  rwa [hn]

/-- The centered estimate specialized to positive-natural triadic cubes. -/
theorem besov_poincare_triadicCube [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ+) (σ : ℝ), 0 < σ → σ ≤ 1 / 2 →
      ∀ u : H1Function (triadicCube d M : Set (Vec d)),
        (3 : ℝ) ^ (-(M.val : ℤ)) * normalizedL2On (triadicCube d M : Set (Vec d))
          (fun x => u x - volumeAverage (triadicCube d M : Set (Vec d)) u.toFun) ≤
        C * cubeBesovNegativeVectorSeminormTwo (originCube d (M.val : ℤ)) σ u.grad := by
  obtain ⟨C, hC, h⟩ := besov_poincare_openCube (d := d)
  refine ⟨C, hC, ?_⟩
  intro M σ hσ hσhalf u
  have h' := h 0 (M.val : ℤ) σ hσ hσhalf
    (u.castDomain (triadicCube_coe_eq_openCube M))
  simpa only [← triadicCube_coe_eq_openCube M, H1Function.toFun_castDomain,
    H1Function.grad_castDomain, add_zero] using h'

end SpontaneousStochasticity.BesovPoincare
