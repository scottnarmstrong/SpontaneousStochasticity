module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Load
import SpontaneousStochasticity.FractionalCaccioppoli.RateBase
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Perturb.HolderCalculus
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.H1.Translation
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra

/-! # Interior energy with an arbitrary translated cutoff and Hölder load -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalAnalysis

open Homogenization MeasureTheory Pairing CoarseObservables ZeroTraceNegativeNorm
open Homogenization.Book Homogenization.Book.Ch02 Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ}

theorem pullback {U V : Set (Vec d)} {z : Vec d} (he : V = translateSet z U)
    (w : H1Function V) :
    ∃ v : H1Function U, (∀ x, v.toFun x = w.toFun (x + z)) ∧ (∀ x, v.grad x = w.grad (x + z)) := by
  subst V
  exact ⟨w.untranslate z, w.untranslate_toFun z, w.untranslate_grad z⟩

private theorem pullback_weak {U V : Set (Vec d)} {z : Vec d} (he : V = translateSet z U)
    {w : H1Function V} {v : H1Function U} (hv : ∀ x, v.grad x = w.grad (x + z))
    {a : CoeffField d} {F : Vec d → Vec d} (hw : IsDivFormWeakSolutionOn a V w F) :
    IsDivFormWeakSolutionOn (fun x => a (x + z)) U v (fun x => F (x + z)) := by
  subst V
  intro φ
  have hh := hw (φ.translate z)
  rw [← setIntegral_comp_addRight_translateSet, ← setIntegral_comp_addRight_translateSet] at hh
  simpa only [H10Function.translate_toH1Function, H1Function.translate_grad,
    add_sub_cancel_right, hv] using hh

private theorem centered_coeff (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (adj : Bool) (ω : ShellSequence d)
    (z : Vec d) (Q : TriadicCube d) (x : Vec d) :
    ((centeredFamily ν m z adj ω).coeffOn Q).toCoeffField x = coeff ν m adj ω (x + z) := by
  cases adj
  · rfl
  · change ν.val • (1 : Mat d) + (Blocks.retainedShellSum m ∅ ∅ ω (x + z)).transpose =
      ν.val • (1 : Mat d) + -Blocks.retainedShellSum m ∅ ∅ ω (x + z)
    rw [Blocks.retainedShellSum_skew]

private theorem centered_symm (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (adj : Bool) (ω : ShellSequence d)
    (z : Vec d) (Q : TriadicCube d) (x : Vec d) :
    symmPart (((centeredFamily ν m z adj ω).coeffOn Q).toCoeffField x) = scalarMatrix ν.val := by
  apply DivergenceFormProcess.Decay.symmPart_scalar_add_skew (centered_coeff ν m adj ω z Q x)
  cases adj
  · exact Blocks.retainedShellSum_skew _ _ _ _ _
  · change (-Blocks.retainedShellSum m ∅ ∅ ω (x + z)).transpose = - -Blocks.retainedShellSum m ∅ ∅ ω (x + z)
    rw [Matrix.transpose_neg, Blocks.retainedShellSum_skew]

theorem spatial_eq {E : Type*} [NormedAddCommGroup E] {z : Vec d} {j : ℤ}
    {f : Vec d → E} (hf : MemLp f 2 (volume.restrict (cube z j))) :
    spatialL2 (cube z j) f = ENNReal.ofReal (normalizedL2On (cube z j) (fun x => ‖f x‖)) := by
  have hv : volume (cube z j) ≠ 0 := (cube_open z j).measure_pos volume (by
    exact ⟨z, by rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
                 exact Metric.mem_ball_self (by positivity)⟩) |>.ne'
  have hn := hf.smul_measure (ENNReal.inv_ne_top.mpr hv)
  rw [spatialL2, hn.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    normalizedL2On, volumeAverage, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, one_div]

private theorem oscillation_sq {j : ℤ} {z : Vec d} {v : H1Function (openCubeSet (originCube d (j + 1)))}
    {w : H1Function (cube z (j + 1))} (hv : ∀ x, v.toFun x = w.toFun (x + z)) :
    let U := cube z (j + 1)
    let Q := openCubeSet (originCube d (j + 1))
    Real.rpow 3 (-2 * ((j + 1 : ℤ) : ℝ)) *
      normalizedL2SqOnSet Q (fun x => v.toFun x - integralAverage Q v.toFun) ≤
      ((3 : ℝ) ^ (-j) * normalizedL2On U (fun x => w.toFun x - volumeAverage U w.toFun)) ^ 2 := by
  intro U Q
  have ht (f : Vec d → ℝ) : volumeAverage U f = volumeAverage Q (fun x => f (x + z)) := by
    rw [show U = translateSet z Q from openCube_eq_translateSet_originCube _ _,
      Ch01.volumeAverage_translateSet_eq_comp_addRight]
  have hmean : integralAverage Q v.toFun = volumeAverage U w.toFun := by
    rw [ht]
    exact congrArg (volumeAverage Q) (funext hv)
  have he : normalizedL2SqOnSet Q (fun x => v.toFun x - integralAverage Q v.toFun) =
      normalizedL2On U (fun x => w.toFun x - volumeAverage U w.toFun) ^ 2 := by
    rw [normalizedL2On_sq, ht (fun x => (w.toFun x - volumeAverage U w.toFun) ^ 2), hmean]
    simp only [normalizedL2SqOnSet, normalizedSetAverage, hv]
  rw [he, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

private theorem gradient_sq {j : ℤ} {z : Vec d} {v : H1Function (openCubeSet (originCube d (j + 1)))}
    {w : H1Function (cube z (j + 1))} (hv : ∀ x, v.grad x = w.grad (x + z)) :
    volumeAverage (cube 0 j) (fun x => vecNormSq (v.grad x)) =
      normalizedL2On (cube z j) (fun x => ‖HilbertVec.ofVec (w.grad x)‖) ^ 2 := by
  rw [normalizedL2On_sq, cube_translate z, Ch01.volumeAverage_translateSet_eq_comp_addRight]
  simp only [hv, HilbertVec.norm_sq_ofVec, vecNormSq]

private theorem scaled_root {a b C B Z X Y : ℝ} (ha : 0 ≤ a) (hc : 0 < C) (hb : 1 ≤ B)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : a * b ^ 2 ≤ C * Z ^ 4 * (B * (X + Y)) ^ 2) :
    Real.sqrt a * b ≤ Real.sqrt C * B * Z ^ 2 * (X + Y) := by
  have hh : 0 ≤ Real.sqrt C * B * Z ^ 2 * (X + Y) := by positivity
  apply le_of_sq_le_sq _ hh
  rw [mul_pow, Real.sq_sqrt ha, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le]
  exact h.trans_eq (by ring)

private theorem energy_eq {j : ℤ} {z : Vec d} (w : H1Function (cube z (j + 1))) (ν s : ℝ) :
    energy ν s (cube z j) w.grad =
      ENNReal.ofReal (Real.sqrt (ν / s) *
        normalizedL2On (cube z j) (fun x => ‖HilbertVec.ofVec (w.grad x)‖)) := by
  have hsub : cube z j ⊆ cube z (j + 1) := by
    rw [cube, cube, Classical.openCube_eq_supBall _ (by positivity),
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hg : MemLp (HilbertVec.ofVec ∘ w.grad) 2 (volume.restrict (cube z j)) :=
    (HilbertVec.ofVecL d).comp_memLp' (w.restrict (cube_open z j) hsub).grad_memVectorL2
  rw [energy, spatial_eq hg, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rfl

private theorem osc_eq {j : ℤ} {z : Vec d} (w : H1Function (cube z j)) :
    let U := cube z j
    let f := fun x => w.toFun x - volumeAverage U w.toFun
    spatialL2 U f = ENNReal.ofReal (normalizedL2On U f) := by
  intro U f
  let := cube_finite z j
  have hf : MemLp f 2 (volume.restrict U) := w.memL2.sub (memLp_const _)
  rw [spatial_eq hf]
  simp only [U, normalizedL2On, Real.norm_eq_abs, sq_abs]

/-- The interior Caccioppoli inequality following Lemma 4.11, with the
relative ellipticity on the outer cube and load weight at the inner scale. -/
theorem _root_.SpontaneousStochasticity.BlockExpansion.cutoffCaccioppoli :
    cutoffCaccioppoliStmt := by
  intro d hd
  let : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB, hload⟩ := half_load (d := d) (by omega)
  obtain ⟨C, hC, hcacc⟩ := FractionalCaccioppoli.fractionalCaccioppoli_quarter_base (d := d)
  refine ⟨Real.sqrt C * B, by positivity, ?_⟩
  intro γ cstar P hP ν m j _ β hβ hβ' z adj ω U s Z w F hw
  let Q := originCube d (j + 1)
  let a := centeredFamily ν m z adj ω
  let G := fun x => F (x + z)
  let p := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
  have hp : p < ∞ := lt_of_le_of_lt (Perturb.perturb_holder_mono subset_closure) hw.1
  let f := fun x => w.toFun x - volumeAverage U w.toFun
  let X := (3 : ℝ) ^ (-j) * normalizedL2On U f
  let Y := (s : ℝ)⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ)) * p.toReal
  have hs : 0 < (s : ℝ) := s.2
  have hx : 0 ≤ X := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hy : 0 ≤ Y := by unfold Y; positivity
  obtain ⟨hm, hW, hb⟩ := hload j z (1 - β) (by linarith only [hβ']) (sub_le_self _ hβ) F hw.1
  obtain ⟨v, hv, hg⟩ := pullback (openCube_eq_translateSet_originCube z (j + 1)) w
  have hw' : IsDivFormWeakSolutionOn (a.coeffOn Q).toCoeffField (openCubeSet Q) v G := by
    rw [show (a.coeffOn Q).toCoeffField = fun x => coeff ν m adj ω (x + z) from
      funext (centered_coeff ν m adj ω z Q)]
    exact pullback_weak (openCube_eq_translateSet_originCube z (j + 1)) hg hw.2
  have ho := (oscillation_sq (w := w) hv).trans
    (pow_le_pow_left₀ hx (show X ≤ B * (X + Y) from
      (le_add_of_nonneg_right hy).trans (le_mul_of_one_le_left (add_nonneg hx hy) hB)) 2)
  have hl := hb.trans (show B * (3 : ℝ) ^ ((1 - β) * (j : ℝ)) * p.toReal ≤
      (s : ℝ) * (B * (X + Y)) by
    calc
      _ = (s : ℝ) * (B * Y) := by dsimp only [Y]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left hx) (zero_le_one.trans hB)) hs.le)
  have he := hcacc (a := a) (g := G) v hs hm hW hw'
    (Filter.Eventually.of_forall (centered_symm ν m adj ω z Q)) ho hl
  have hz : LambdaS Q (1 / 4) a / (s : ℝ) + (s : ℝ) / lambdaS Q (1 / 4) a = Z := by
    unfold Z relativeCoarseEllipticity LambdaS lambdaS
    rw [div_eq_inv_mul (LambdaSq Q (1 / 4) (.finite 1) a),
      div_eq_mul_inv (s : ℝ) (lambdaSq Q (1 / 4) (.finite 1) a)]
  rw [hz, show j + 1 - 1 = j by omega, gradient_sq (w := w) hg] at he
  have hr := scaled_root (div_nonneg ν.2.le hs.le) hC hB hx hy he
  have hl' : loadSize j β s U F = ENNReal.ofReal Y := by
    change _ * p = _
    unfold Y
    rw [ENNReal.ofReal_mul (by positivity :
      0 ≤ (s : ℝ)⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))), ENNReal.ofReal_toReal hp.ne]
  rw [energy_eq w, hl', osc_eq w, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hx hy, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hr

end SpontaneousStochasticity.BlockExpansion.LocalAnalysis
