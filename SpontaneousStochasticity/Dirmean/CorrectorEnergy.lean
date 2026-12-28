module

public import SpontaneousStochasticity.Interfaces.Dirmean
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import SpontaneousStochasticity.FractionalCaccioppoli.Base
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction

/-! # Harmonic corrector differences and their interior energy -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Homogenization.Book.Ch03 MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Form
open scoped ENNReal

/-- Subtracting solutions of the same homogeneous equation preserves
harmonicity, including for the nonsymmetric orientation. -/
theorem dirichlet_difference_harmonic {d : ℕ} {Q : Set (Vec d)} {A : CoeffField d}
    {ν L : ℝ} (ha : IsEllipticFieldOn ν L Q A) {w u : H1Function Q}
    (hw : IsDivFormWeakSolutionOn A Q w 0) (hu : IsDivFormWeakSolutionOn A Q u 0) :
    IsDivFormWeakSolutionOn A Q (w - u) 0 := by
  have hh (v : H1Function Q) (hv : IsDivFormWeakSolutionOn A Q v 0) :
      IsScalarForcedWeakSolution A Q (fun _ => (0 : ℝ)) v := by
    refine ⟨MemLp.zero, fun φ => ?_⟩
    simpa only [Pi.zero_apply, vecDot_zero_left, zero_mul, integral_zero, neg_zero] using hv φ
  intro φ
  simpa only [sub_self, zero_mul, integral_zero, Pi.zero_apply, vecDot_zero_left, neg_zero]
    using ((hh w hw).sub ha (hh u hu)).2 φ

/-- Centering the difference of the two potentials costs at most the sum
of the source's stationary and zero-trace corrector norms. -/
theorem dirichlet_difference_oscillation {d : ℕ} {n : ℤ}
    (w u : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ n))) (e : Vec d) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let φ := fun x => u.toFun x - vecDot e x
    let h := fun x => w.toFun x - vecDot e x
    oscillationScaled n Q (w - u).toFun ≤ Interfaces.Fixed.fixedCutoffCorrectorSize n φ h := by
  intro Q φ h
  let R := (3 : ℝ) ^ n
  let H := Resolvent.killed_openCube_domain (0 : Vec d) R
  let : IsFiniteMeasure (volumeMeasureOn Q) := H.isFiniteMeasure_restrict_volume
  let a := H1Function.affineOnIsSobolevRegularDomain H.isSobolevRegularDomain e
  have ha (x : Vec d) : a.toFun x = vecDot e x := H1Function.affineOnIsSobolevRegularDomain_apply _ _ _
  have hφ : MemLp φ 2 (volumeMeasureOn Q) := by
    have hh := (u - a).memL2
    simpa only [H1Function.sub_toFun, ha] using hh
  have hh : MemLp h 2 (volumeMeasureOn Q) := by
    have hh := (w - a).memL2
    simpa only [H1Function.sub_toFun, ha] using hh
  have hμ := Classical.volume_openCube_side (0 : Vec d) (zpow_pos (show (0 : ℝ) < 3 by norm_num) n)
  have hpos : 0 < volume Q := by
    change 0 < volume (openCube (0 : Vec d) ((3 : ℝ) ^ n))
    rw [hμ]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hfin : volume Q ≠ ⊤ := hμ.trans_ne ENNReal.ofReal_ne_top
  have hf : MemLp (fun x => -(φ x - volumeAverage Q φ)) 2 (volumeMeasureOn Q) :=
    (hφ.sub (memLp_const _)).neg
  have htriangle := normalizedL2On_add_le hh hf
  rw [normalizedL2On_neg] at htriangle
  have hfun : (fun x => (w - u).toFun x - -volumeAverage Q φ) =
      fun x => h x + -(φ x - volumeAverage Q φ) := by
    funext x
    simp only [H1Function.sub_toFun, h, φ]
    ring
  have hmin := normalizedL2On_sub_average_le_sub_const hpos hfin
    ((w - u).memL2.integrable one_le_two) (w - u).memL2.integrable_sq (-volumeAverage Q φ)
  rw [hfun] at hmin
  change _ ≤ (3 : ℝ) ^ (-n) * (normalizedL2On Q (fun x => φ x - volumeAverage Q φ) + normalizedL2On Q h)
  rw [add_comm]
  exact mul_le_mul_of_nonneg_left (hmin.trans htriangle) (by positivity)

private theorem dirichlet_zero_force_sobolev {d : ℕ} (Q : TriadicCube d) :
    Legacy.ForceSobolevRegularity Q (1 / 2) (fun _ => (0 : Vec d)) := by
  intro i
  simp only [Pi.zero_apply, Homogenization.Book.Ch01.Legacy.MemFractionalSobolev,
    Gagliardo.MemWsp]
  refine ⟨MemLp.zero, ?_⟩
  change Gagliardo.cubeGagliardoESeminorm Q (1 / 2) 2 (0 : Vec d → ℝ) < ⊤
  rw [Gagliardo.cubeGagliardoESeminorm_zero]
  exact ENNReal.zero_lt_top

private theorem dirichlet_zero_force_seminorm {d : ℕ} (Q : TriadicCube d) :
    Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (1 / 2) (fun _ => (0 : Vec d)) = 0 := by
  change cubeBesovScaleWeight (-(1 / 2)) Q *
    (∑ _i : Fin d, (Gagliardo.cubeGagliardoESeminorm Q (1 / 2) 2 (0 : Vec d → ℝ)).toReal) = 0
  rw [Gagliardo.cubeGagliardoESeminorm_zero]
  simp only [ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero]

private theorem dirichlet_cast_weak {d : ℕ} {W U : Set (Vec d)} (hW : U = W)
    {A : CoeffField d} {u : H1Function U} (hu : IsDivFormWeakSolutionOn A U u 0) :
    IsDivFormWeakSolutionOn A W (castH1Domain hW u) 0 := by
  subst W
  exact hu

/-- The averaged interior Caccioppoli estimate at one quarter, specialized
to a harmonic difference. Its square root costs two powers of the relative
ellipticity; this is sufficient since the cutoff ellipticity has all moments. -/
theorem exists_dirichlet_inner_energy_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (a : Homogenization.Book.Ch02.TriadicCoeffFamily d)
      (ν : ℝ) (_hν : 0 < ν) (σ : Set.Ioi (0 : ℝ)),
      let Q := originCube d n
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (n - 1))
      let A := (a.coeffOn Q).toCoeffField
      (∀ x ∈ U, symmPart (A x) = ν • (1 : Mat d)) →
      ∀ u : H1Function U, IsDivFormWeakSolutionOn A U u 0 →
      Interfaces.Energy.blockNormalizedEnergy ν σ V u.grad ≤
        C * CoarseObservables.relativeCoarseEllipticity Q a (1 / 4) σ ^ 2 *
          oscillationScaled n U u.toFun := by
  obtain ⟨C, hC, hc⟩ := FractionalCaccioppoli.fractionalCaccioppoli_quarter_average (d := d)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro n a ν hν σ Q U V A hA u hu
  let W := (Homogenization.Book.Ch02.cubeDomain Q : Set (Vec d))
  have hW : W = U := by
    dsimp only [W, U, Q]
    rw [Homogenization.Book.Ch02.cubeDomain_coe, ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube,
      translateSet_zero]
  let w := castH1Domain hW.symm u
  have hf : w.toFun = u.toFun := castH1Domain_toFun _ _
  have hg : w.grad = u.grad := castH1Domain_grad _ _
  let sol : ForcedCubeSolution Q a (fun _ => 0) := ⟨w, fun φ => by
    have h' : IsDivFormWeakSolutionOn A W w 0 := dirichlet_cast_weak hW.symm hu
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using h' φ⟩
  have hh := hc sol σ.2 (dirichlet_zero_force_sobolev Q)
  dsimp only at hh
  rw [dirichlet_zero_force_seminorm, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hh
  have hsub : V ⊆ U := by
    dsimp only [V, U]
    rw [Classical.openCube_eq_supBall 0 (zpow_pos (by norm_num) (n - 1)),
      Classical.openCube_eq_supBall 0 (zpow_pos (by norm_num) n)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hmeas : MeasurableSet V := (Resolvent.killed_openCube_domain 0 _).isOpen.measurableSet
  have he : localizedCoeffEnergyValue V (a.coeffOn Q) sol.toH1 =
      ν * volumeAverage V (fun x => vecNormSq (u.grad x)) := by
    unfold localizedCoeffEnergyValue normalizedSetAverage
    change (volume V).toReal⁻¹ * (∫ x in V, coefficientEnergyDensity A w.grad x) =
      ν * ((volume V).toReal⁻¹ * ∫ x in V, vecNormSq (u.grad x))
    rw [mul_left_comm ν]
    apply congrArg ((volume V).toReal⁻¹ * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hmeas] with x hx
    change coefficientEnergyDensity A w.grad x = ν * vecNormSq (u.grad x)
    simp only [coefficientEnergyDensity, hg, hA x (hsub hx), matVecMul_smul_one,
      vecDot_smul_right, vecNormSq]
  let Z := CoarseObservables.relativeCoarseEllipticity Q a (1 / 4) σ
  have hZ : (Homogenization.Book.Ch02.LambdaS Q (1 / 4) a / (σ : ℝ) +
    (σ : ℝ) / Homogenization.Book.Ch02.lambdaS Q (1 / 4) a) = Z := by
    simp only [Z, CoarseObservables.relativeCoarseEllipticity, Homogenization.Book.Ch02.LambdaS,
      Homogenization.Book.Ch02.lambdaS, div_eq_mul_inv, mul_comm]
  have hpow : Real.rpow 3 (-2 * (n : ℝ)) = ((3 : ℝ) ^ (-n)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  have hosc : normalizedL2SqOnSet (openCubeSet Q)
      (fun x => sol.toH1.toFun x - integralAverage (openCubeSet Q) sol.toH1.toFun) =
      (normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun)) ^ 2 := by
    rw [normalizedL2On_sq]
    change normalizedL2SqOnSet W (fun x => w.toFun x - volumeAverage W w.toFun) = _
    rw [hf, hW]
    rfl
  change localizedCoeffEnergyValue V (a.coeffOn Q) sol.toH1 / (σ : ℝ) ≤
    C * _ ^ 4 * (Real.rpow 3 (-2 * (n : ℝ)) * _) at hh
  rw [he, hZ, hpow, hosc] at hh
  let D := Interfaces.Energy.blockNormalizedEnergy ν σ V u.grad
  have hD₀ : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hD : D ^ 2 = (ν / (σ : ℝ)) * volumeAverage V (fun x => vecNormSq (u.grad x)) := by
    dsimp only [D, Interfaces.Common.blockNormalizedEnergy]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hν.le σ.2.le), normalizedL2On_sq]
    simp only [HilbertVec.norm_sq_eq_vecDot, vecNormSq]
  apply (sq_le_sq₀ hD₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (oscillationScaled_nonneg _ _ _))).mp
  rw [hD, oscillationScaled, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le, ← pow_mul]
  exact hh.trans_eq' (by ring)

end SpontaneousStochasticity.Dirmean
