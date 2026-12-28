module

public import SpontaneousStochasticity.Cellpair.Minimizer
import SpontaneousStochasticity.Cellpair.GeometricSum
import SpontaneousStochasticity.Cellpair.H1Projection
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.SharpDirichletHessian
import SpontaneousStochasticity.FractionalNecas.Poisson
import Homogenization.Sobolev.Foundations.ZeroTraceAverages
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.HessianGradientH1

/-! # The cell corrector estimate with the constant used in §10 -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open scoped ENNReal Topology

private theorem cellpair_scale_step {d : ℕ} (Q : Homogenization.TriadicCube d)
    (n : ℕ) {a : ℝ} :
    (cubeScaleFactor Q / (3 : ℝ) ^ n) *
        (cubeScaleFactor Q / (3 : ℝ) ^ (n + 1)) ^ (-a / 2) =
      3 * (3 : ℝ) ^ (((Q.scale : ℝ) - ((n : ℝ) + 1)) * (1 - a / 2)) := by
  let r := cubeScaleFactor Q / (3 : ℝ) ^ (n + 1)
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  have he : cubeScaleFactor Q / (3 : ℝ) ^ n = 3 * r := by
    dsimp only [r]
    rw [pow_succ]
    field_simp
  rw [he, mul_assoc, ← Real.rpow_one r, ← Real.rpow_add hr]
  congr 1
  rw [show (1 : ℝ) + -a / 2 = 1 - a / 2 by ring]
  dsimp only [r, cubeScaleFactor]
  rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_sub (by norm_num),
    ← Real.rpow_mul (by norm_num), Nat.cast_add, Nat.cast_one]

/-- Subcell cost bounds imply the sharp corrector bound for the affine
gradient and solenoidal current. It applies to either sign of the stream. -/
theorem norm_cellpair_corrector_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (ν : {v : ℝ // 0 < v}) (reverse : Bool)
    {K a : ℝ} (hK : 1 ≤ K) (_ : 0 < a) (ha' : a ≤ 1 / 2)
    (hcost : ∀ n : ℕ, 0 < n → ∀ R ∈ descendantsAtDepth Q n,
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
        (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
        K * cubeScaleFactor R ^ (-a))
    (w : H10Function (openCubeSet Q)) (P : BlockVec d) {ξ : Vec d → Vec d}
    (hξ : MemVectorL2 (openCubeSet Q) ξ)
    (hξ0 : IsSolenoidalZeroNormalTraceOn (openCubeSet Q) ξ) :
    let Y : DoubledField d := ⟨fun x => P.1 + w.toH1Function.grad x, fun x => P.2 + ξ x⟩
    ‖toScalarL2 w.toH1Function.memL2‖ ≤
      Real.sqrt (d : ℝ) * Real.sqrt K * cubeScaleFactor Q ^ (1 - a / 2) *
        Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
          (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Y Y x) := by
  let U := openCubeSet Q
  let : IsFiniteMeasure (volumeMeasureOn U) := Domain.instIsFiniteMeasureVolumeMeasureOn (cubeDomain Q)
  let F (x : Vec d) := P.1 + w.toH1Function.grad x
  let Y : DoubledField d := ⟨F, fun x => P.2 + ξ x⟩
  let E := ∫ x in U, doubledBlockPairingIntegrand (cubeDomain Q)
    (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Y Y x
  let W := ‖toScalarL2 w.toH1Function.memL2‖
  let b := 1 - a / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hF : MemVectorL2 U F :=
    (memLp_const P.1).add w.toH1Function.grad_memVectorL2
  obtain ⟨φ, hφ⟩ := SpontaneousStochasticity.FractionalNecas.exists_cube_dirichlet_poisson Q
    w.toH1Function.memL2
  obtain ⟨H, hH⟩ := exists_cellpair_dirichlet_hessian_sq_eq Q w.toH1Function.memL2 φ hφ
  let G := φ.toH1Function.grad
  have hG : MemVectorL2 U G := φ.toH1Function.grad_memVectorL2
  have hGint : (fun i => ∫ x in U, G x i) = 0 :=
    IsPotentialZeroTraceOn.integral_eq_zero ⟨φ, rfl⟩
  have hG0 : cubeAverageVec Q G = 0 := by
    funext i
    change (cubeVolume Q)⁻¹ * (∫ x in cubeSet Q, G x i) = 0
    rw [setIntegral_cubeSet_eq_setIntegral_openCubeSet, congrFun hGint i, Pi.zero_apply, mul_zero]
  have htop : (∫ x in U, vecDot (cubeProjectionVec Q 0 F x) (cubeProjectionVec Q 0 G x)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [cubeProjectionVec_zero_eq_cubeAverageVec_of_mem_cubeSet Q G (openCubeSet_subset_cubeSet Q hx),
      hG0, vecDot_zero_right]
  have hwSq : W ^ 2 = ∫ x in U, (w.toH1Function.toFun x) ^ 2 := by
    dsimp only [W, toScalarL2]
    rw [Lp.norm_toLp]
    exact toReal_eLpNorm_two_sq_eq_integral_sq w.toH1Function.memL2
  have hpair : (∫ x in U, vecDot (F x) (G x)) = W ^ 2 := by
    change (∫ x in U, vecDot (P.1 + w.toH1Function.grad x) (G x)) = _
    simp_rw [vecDot_add_left]
    rw [integral_add (integrableOn_vecDot_of_memVectorL2 (memLp_const P.1) hG)
      (integrableOn_vecDot_of_memVectorL2 w.toH1Function.grad_memVectorL2 hG)]
    have he : (∫ x in U, vecDot P.1 (G x)) = 0 := by
      unfold vecDot
      rw [integral_finsetSum Finset.univ (f := fun i x => P.1 i * G x i)
        (fun i _ => ((hG.eval i).integrable (by norm_num)).const_mul (P.1 i))]
      apply Finset.sum_eq_zero
      intro i _
      rw [integral_const_mul, congrFun hGint i, Pi.zero_apply, mul_zero]
    rw [he, zero_add]
    simp_rw [vecDot_comm (w.toH1Function.grad _) (G _)]
    rw [hφ w, hwSq]
    apply integral_congr_ae
    filter_upwards with x
    ring
  let A (n : ℕ) := ∫ x in U,
    vecDot (cubeProjectionVec Q (n + 1) F x) (G x - cubeProjectionVec Q n G x)
  let L := 3 * Real.sqrt (d : ℝ) / Real.pi * Real.sqrt K * Real.sqrt E * W
  have hL : 0 ≤ L := by positivity
  have hterm (n : ℕ) : |A n| ≤ L * (3 : ℝ) ^ (((Q.scale : ℝ) - ((n : ℝ) + 1)) * b) := by
    let r (j : ℕ) := cubeScaleFactor Q / (3 : ℝ) ^ j
    have hr (j : ℕ) : 0 < r j := by dsimp [r, cubeScaleFactor]; positivity
    have hproj := integral_cellpair_corrector_projection_sq_le hgamma k Q (n + 1) ν
      reverse w P hξ hξ0 (B := K * r (n + 1) ^ (-a))
      (fun R hR => by
        have h := hcost (n + 1) (Nat.succ_pos n) R hR
        rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR] at h
        exact h)
    have hP := memVectorL2_cellpair_projection Q (n + 1) F
    have hR := hG.sub (memVectorL2_cellpair_projection Q n G)
    have hPnorm : ‖toHilbertVectorL2OfVecField hP‖ ≤
        Real.sqrt K * r (n + 1) ^ (-a / 2) * Real.sqrt E := by
      have hRpow : (r (n + 1) ^ (-a / 2)) ^ 2 = r (n + 1) ^ (-a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hr (n + 1)).le]
        congr 1
        push_cast
        ring
      apply le_of_sq_le_sq _ (by positivity [hr (n + 1)])
      rw [cellpair_vector_L2_sq_eq, mul_pow, mul_pow, Real.sq_sqrt hK0, hRpow]
      have hE : 0 ≤ E := integral_nonneg_of_ae
        ((anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse).aeElliptic.mono fun x hx =>
          blockMatrixOfCoeff_quadratic_nonneg hx (Y.eval x))
      rw [Real.sq_sqrt hE]
      exact hproj
    have hRnorm : ‖toHilbertVectorL2OfVecField hR‖ ≤
        Real.sqrt (d : ℝ) * (r n / Real.pi) * W := by
      apply le_of_sq_le_sq _ (by positivity [hr n])
      rw [cellpair_vector_L2_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), hwSq]
      have he := integral_cellpair_projection_error_sq_le Q n H.gradCoordH1Function
      change _ ≤ (d : ℝ) * (r n / Real.pi) ^ 2 * _ at he
      simp only [HasWeakHessianOn.gradCoordH1Function_grad_apply, hH] at he
      exact he
    have hc := (abs_integral_cellpair_vecDot_le hP hR).trans
      (mul_le_mul hPnorm hRnorm (norm_nonneg _) (by positivity [hr (n + 1)]))
    change |A n| ≤ _ at hc
    refine hc.trans_eq ?_
    have he := cellpair_scale_step Q n (a := a)
    dsimp only [r] at he ⊢
    calc
      _ = (Real.sqrt (d : ℝ) / Real.pi * Real.sqrt K * Real.sqrt E * W) *
          ((cubeScaleFactor Q / (3 : ℝ) ^ n) *
            (cubeScaleFactor Q / (3 : ℝ) ^ (n + 1)) ^ (-a / 2)) := by ring
      _ = _ := by rw [he]; dsimp only [L, b]; ring
  have ht := (tendsto_cellpair_telescope_on_union Q 0 (descendantsAtDepth Q 0)
    (fun _ hx => hx) hF hG)
  have hu := ae_eq_openCubeSet_iUnion_cellpair_descendants Q 0
  have ht' : Tendsto (fun N => ∑ n ∈ Finset.range N, A n) atTop (𝓝 (W ^ 2)) := by
    rw [← hpair, setIntegral_congr_set hu]
    refine ht.congr ?_
    intro N
    simp only [zero_add]
    rw [← setIntegral_congr_set hu, htop, zero_add]
    apply Finset.sum_congr rfl
    intro n _
    rw [← setIntegral_congr_set hu]
    exact integral_cellpair_projection_increment_eq_residual Q n F G hG
  let D := (3 : ℝ) ^ b - 1
  have hD : 0 < D := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb)
  have hseries := (hasSum_triadic_strict_scales Q.scale hb).mul_left L
  have hl := le_of_tendsto_of_tendsto ht' hseries.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N => Finset.sum_le_sum fun n _ =>
      (le_abs_self (A n)).trans (hterm n))
  have hrQ : (3 : ℝ) ^ ((Q.scale : ℝ) * b) = cubeScaleFactor Q ^ b := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_intCast, cubeScaleFactor]
  rw [hrQ] at hl
  have hcoef : 3 / (Real.pi * D) ≤ 1 := by
    have hDb : (3 : ℝ) ^ (3 / 4 : ℝ) - 1 ≤ D :=
      sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [b]; linarith)) _
    have hsmall : 0 < (3 : ℝ) ^ (3 / 4 : ℝ) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
    exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
      (mul_pos Real.pi_pos hsmall) (mul_le_mul_of_nonneg_left hDb Real.pi_pos.le)).trans
        triadic_corrector_geometric_factor_lt_one.le
  let B := Real.sqrt (d : ℝ) * Real.sqrt K * cubeScaleFactor Q ^ b * Real.sqrt E
  have hB : 0 ≤ B := by positivity [show 0 < cubeScaleFactor Q by unfold cubeScaleFactor; positivity]
  change W ≤ B
  by_cases hw : W = 0
  · rw [hw]; exact hB
  have hW : 0 < W := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
  have hbound : W ^ 2 ≤ B * W := by
    change _ ≤ L * (cubeScaleFactor Q ^ b / D) at hl
    have he : L * (cubeScaleFactor Q ^ b / D) = (3 / (Real.pi * D)) * (B * W) := by
      dsimp only [L, B]
      ring
    rw [he] at hl
    exact hl.trans (mul_le_of_le_one_left (mul_nonneg hB hW.le) hcoef)
  exact le_of_mul_le_mul_right (by simpa only [pow_two] using hbound) hW

end SpontaneousStochasticity.Cellpair
