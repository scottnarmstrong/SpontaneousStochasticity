module

public import SpontaneousStochasticity.Contain.Subsolution
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.Contain.MoserStep
import SpontaneousStochasticity.Contain.BallNormalization
import SpontaneousStochasticity.Contain.MoserProduct
import SpontaneousStochasticity.Contain.MoserEndpoint
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PenalizationEverywhere
import Homogenization.Book.Ch01.Theorems.MeanSquareDeviation
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.BallForcing
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The polynomial (L^2)-to-pointwise local maximum estimate -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open Homogenization.Book.Ch01 (volume_euclideanBall_ne_top volume_euclideanBall_toReal_ne_zero)
open DivergenceFormProcess.Form
open scoped ENNReal Topology

variable {d : ℕ}

private theorem containment_ball_mono (z : Vec d) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    euclideanBall z r ⊆ euclideanBall z R := fun _ hx =>
  hx.trans_le (pow_le_pow_left₀ hr hrR 2)

private theorem containment_ball_power_readout {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    {s : ℝ} (hs : 0 < s) (p : ℝ≥0∞) :
    eLpNorm (fun x => f x ^ s) p μ = eLpNorm f (p * ENNReal.ofReal s) μ ^ s := by
  calc
    _ = eLpNorm (fun x => ‖f x‖ ^ s) p μ := by
      apply eLpNorm_congr_ae
      filter_upwards [hf0] with x hx
      rw [Real.norm_of_nonneg hx]
    _ = _ := eLpNorm_norm_rpow f hf hs

private theorem containment_moser_step_normalize (hd : 2 ≤ d) {μ₁ μ₂ : Measure (Vec d)}
    {m m' : ℝ≥0∞} (hm0 : m ≠ 0) (hmt : m ≠ ∞) (hsmall : m' ≤ m)
    {f : Vec d → ℝ} (hf₁ : AEStronglyMeasurable f μ₁) (hf₂ : AEStronglyMeasurable f μ₂)
    {D : ℝ≥0∞}
    (h : eLpNorm f (ENNReal.ofReal (2 * d / (d - 1))) μ₁ ≤
      D * (m' ^ ((2 * (d : ℝ))⁻¹) * eLpNorm f 2 μ₂)) :
    eLpNorm f (ENNReal.ofReal (2 * d / (d - 1))) (m⁻¹ • μ₁) ≤
      D * m ^ ((d : ℝ)⁻¹) * eLpNorm f 2 (m⁻¹ • μ₂) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 ≤ 2 * (d : ℝ) / (d - 1) := div_nonneg (by positivity) (by linarith)
  rw [containment_eLpNorm_inv_smul hf₁ m hq, ← ENNReal.ofReal_ofNat (n := 2),
    containment_eLpNorm_inv_smul hf₂ m (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine (mul_le_mul' le_rfl (h.trans
    (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hsmall (by positivity)) le_rfl)))).trans_eq ?_
  calc
    _ = D * (m ^ (-((2 * (d : ℝ) / (d - 1))⁻¹)) * m ^ ((2 * (d : ℝ))⁻¹)) *
        eLpNorm f 2 μ₂ := by ac_rfl
    _ = _ := by rw [containment_gain_measure_factor hd hm0 hmt]; ac_rfl

/-- The subcritical Moser iteration for bounded nonnegative weak subsolutions on
a ball. The continuous representative is bounded at every point of the
half-radius ball, with polynomial dependence on (A/
u). -/
theorem containment_exists_local_maximum (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ B S : ℝ, 0 < B ∧ 0 ≤ S ∧
      ∀ (z : Vec d) {ρ : ℝ}, 0 < ρ →
      let U := euclideanBall z (2 * ρ)
      ∀ {nu A : ℝ}, 0 < nu → nu ≤ A →
      ∀ {a : CoeffField d}, Measurable a →
      (∀ x ∈ U, matrixOperatorNorm (a x) ≤ A) →
      (∀ x ∈ U, ∀ p, vecDot (matVecMul (a x) p) p = nu * vecNormSq p) →
      ∀ {u : H1Function U},
      IsWeakMatrixSubsolution a U u →
      ∀ {M : ℝ}, 0 ≤ M → (∀ᵐ x ∂volume.restrict U, 0 ≤ u.toFun x ∧ u.toFun x ≤ M) →
      ∀ {w : Vec d → ℝ}, ContinuousOn w U → u.toFun =ᵐ[volume.restrict U] w →
      ∀ x ∈ euclideanBall z ρ,
        |w x| ≤ B * (A / nu) ^ S *
          Real.sqrt ((ρ ^ d)⁻¹ * ∫ y in U, u.toFun y ^ 2) := by
  obtain ⟨C, hC, hstep⟩ := containment_exists_moser_step d hd
  let χ : ℝ := d / ((d : ℝ) - 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hχ : 1 < χ := by
    dsimp only [χ]
    rw [one_lt_div (by linarith)]
    linarith
  have hχ0 := zero_lt_one.trans hχ
  let k := volume (euclideanBall (0 : Vec d) 1) ^ ((d : ℝ)⁻¹)
  have hk_ne_top : k ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (volume_euclideanBall_ne_top _ _)
  have hkvol : volume (euclideanBall (0 : Vec d) 1) ≠ 0 := by
    intro h
    exact volume_euclideanBall_toReal_ne_zero (0 : Vec d) (by norm_num : (0 : ℝ) < 1)
      (by rw [h, ENNReal.toReal_zero])
  have hk0 : k ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hkvol)
    (volume_euclideanBall_ne_top _ _)).ne'
  let J := C * k.toReal
  have hJ : 0 < J := mul_pos hC (ENNReal.toReal_pos hk0 hk_ne_top)
  obtain ⟨B, S, hB, hS, hprod⟩ := containment_exists_moser_product hχ hJ
  let c := (volume (euclideanBall (0 : Vec d) 1)).toReal
  let scale := Real.sqrt (c⁻¹ * (2 : ℝ)⁻¹ ^ d)
  have hc : 0 < c := ENNReal.toReal_pos hkvol (volume_euclideanBall_ne_top _ _)
  have hscale : 0 < scale := Real.sqrt_pos.2 (by positivity)
  refine ⟨B * scale, S, mul_pos hB hscale, hS, ?_⟩
  intro z ρ hρ U nu A hnu hA a ham ha hquad u hu M hM huM w hw hwEq x hx
  let m := volume U
  have hm0 : m ≠ 0 := by
    intro hm
    exact volume_euclideanBall_toReal_ne_zero z (by positivity : 0 < 2 * ρ)
      (by change m.toReal = 0; rw [hm, ENNReal.toReal_zero])
  have hmt : m ≠ ∞ := volume_euclideanBall_ne_top z (2 * ρ)
  have hK : 1 ≤ A / nu := (le_div_iff₀ hnu).2 (by simpa only [one_mul] using hA)
  let r (n : ℕ) := ρ + ρ / (2 : ℝ) ^ n
  let V (n : ℕ) := euclideanBall z (r n)
  let μ (n : ℕ) := m⁻¹ • volume.restrict (V n)
  have hrρ (n : ℕ) : ρ < r n := lt_add_of_pos_right _ (by positivity)
  have hrU (n : ℕ) : r n ≤ 2 * ρ := by
    have hh := div_le_self hρ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n))
    dsimp only [r]
    linarith
  have hgap (n : ℕ) : r n - r (n + 1) = ρ / (2 * (2 : ℝ) ^ n) := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have hsub (n : ℕ) : V n ⊆ U :=
    containment_ball_mono z (hρ.trans (hrρ n)).le (hrU n)
  have hnon (n : ℕ) : ∀ᵐ y ∂volume.restrict (V n), 0 ≤ u.toFun y ∧ u.toFun y ≤ M :=
    (ae_mono (Measure.restrict_mono (hsub n) le_rfl)) huM
  have huMeas (n : ℕ) : AEStronglyMeasurable u.toFun (volume.restrict (V n)) :=
    u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono (hsub n) le_rfl)
  let N (n : ℕ) := eLpNorm u.toFun (ENNReal.ofReal (2 * χ ^ n)) (μ n)
  have hrec (n : ℕ) : N (n + 1) ^ (χ ^ n) ≤
      ENNReal.ofReal (8 * J * (2 * χ) ^ n * (A / nu)) * N n ^ (χ ^ n) := by
    have hrlt : r (n + 1) < r n := by
      apply sub_pos.mp
      rw [hgap]
      positivity
    have hχs : 1 ≤ χ ^ n := one_le_pow₀ hχ.le
    have hχpos : 0 < χ ^ n := pow_pos hχ0 _
    have hV : IsOpen (V n) := isOpen_euclideanBall z (r n)
    have hweak := containment_subsolution_restrict hu hV (hsub n)
    have hh := hstep z (hρ.trans (hrρ (n + 1))) hrlt hnu hA ham
      (fun y hy => ha y (hsub n hy)) (fun y hy => hquad y (hsub n hy))
      (u := u.restrict hV (hsub n)) hweak hM (hnon n) hχs
    have hh' := containment_moser_step_normalize hd hm0 hmt (measure_mono (hsub n))
      ((Real.continuous_rpow_const hχpos.le).comp_aestronglyMeasurable (huMeas (n + 1)))
      ((Real.continuous_rpow_const hχpos.le).comp_aestronglyMeasurable (huMeas n)) hh
    change eLpNorm (fun y => u.toFun y ^ (χ ^ n)) (ENNReal.ofReal (2 * d / (d - 1))) (μ (n + 1)) ≤
      ENNReal.ofReal (C * χ ^ n * (A / nu) / (r n - r (n + 1))) * m ^ ((d : ℝ)⁻¹) *
        eLpNorm (fun y => u.toFun y ^ (χ ^ n)) 2 (μ n) at hh'
    have hpow (j : ℕ) (p : ℝ≥0∞) :
        eLpNorm (fun y => u.toFun y ^ (χ ^ n)) p (μ j) =
          eLpNorm u.toFun (p * ENNReal.ofReal (χ ^ n)) (μ j) ^ (χ ^ n) :=
      containment_ball_power_readout ((huMeas j).smul_measure _)
        (Measure.ae_smul_measure ((hnon j).mono fun _ hy => hy.1) m⁻¹) hχpos p
    have hp₁ : ENNReal.ofReal (2 * d / (d - 1)) * ENNReal.ofReal (χ ^ n) =
        ENNReal.ofReal (2 * χ ^ (n + 1)) := by
      rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * (d : ℝ) / (d - 1) from div_nonneg (by positivity) (by linarith))]
      congr 1
      rw [pow_succ]
      dsimp only [χ]
      ring
    have hp₂ : (2 : ℝ≥0∞) * ENNReal.ofReal (χ ^ n) = ENNReal.ofReal (2 * χ ^ n) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [hpow (n + 1), hpow n, hp₁, hp₂] at hh'
    change N (n + 1) ^ (χ ^ n) ≤ _ at hh'
    refine hh'.trans (mul_le_mul' ?_ le_rfl)
    change ENNReal.ofReal (C * χ ^ n * (A / nu) / (r n - r (n + 1))) *
      (volume (euclideanBall z (2 * ρ))) ^ ((d : ℝ)⁻¹) ≤ _
    rw [containment_ball_volume_root z (by positivity : 0 < 2 * ρ)]
    change ENNReal.ofReal (C * χ ^ n * (A / nu) / (r n - r (n + 1))) *
      (k * ENNReal.ofReal (2 * ρ)) ≤ _
    have hD : 0 ≤ C * χ ^ n * (A / nu) / (r n - r (n + 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg hC.le hχpos.le) (zero_le_one.trans hK))
        (sub_nonneg.mpr hrlt.le)
    rw [← ENNReal.ofReal_toReal hk_ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    rw [hgap]
    have hcoef : C * χ ^ n * (A / nu) / (ρ / (2 * (2 : ℝ) ^ n)) * (k.toReal * (2 * ρ)) =
        4 * J * (2 * χ) ^ n * (A / nu) := by
      rw [mul_pow]
      dsimp only [J]
      field_simp
      ring
    rw [hcoef]
    gcongr
    norm_num
  have hN := hprod (A / nu) hK N hrec
  have hzero : V 0 = U := by
    change euclideanBall z (ρ + ρ / (2 : ℝ) ^ (0 : ℕ)) = euclideanBall z (2 * ρ)
    rw [pow_zero, div_one, two_mul]
  let L := B * (A / nu) ^ S *
    Real.sqrt (m.toReal⁻¹ * ∫ y in U, u.toFun y ^ 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    positivity
  have hN0 : ENNReal.ofReal (B * (A / nu) ^ S) * N 0 = ENNReal.ofReal L := by
    dsimp only [N, μ, L]
    rw [hzero, pow_zero, mul_one, ENNReal.ofReal_ofNat,
      containment_eLpNorm_two_inv_smul u.memL2 hm0,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ B * (A / nu) ^ S)]
  let μinner := m⁻¹ • volume.restrict (euclideanBall z ρ)
  have hBnd (n : ℕ) : eLpNorm u.toFun (ENNReal.ofReal (2 * χ ^ n)) μinner ≤ ENNReal.ofReal L := by
    rw [← hN0]
    refine (eLpNorm_mono_measure _ ?_).trans (hN n)
    apply Measure.le_iff'.2
    intro W
    simp only [μinner, μ, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.le_iff'.1
      (Measure.restrict_mono (containment_ball_mono z hρ.le (hrρ n).le) le_rfl) W)
  have hInner := containment_ball_mono z hρ.le (show ρ ≤ 2 * ρ by linarith)
  have hmeasInner := u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hInner le_rfl)
  have hae := containment_ae_bound_of_eLpNorm_bounds (hmeasInner.smul_measure m⁻¹)
    (fun n => mul_pos (by norm_num) (pow_pos hχ0 n))
    (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt hχ)) hL hBnd
  have hae' := (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hmt)).mp hae
  have heq := (ae_mono (Measure.restrict_mono hInner le_rfl)) hwEq
  have hpoint := le_of_ae_le_of_continuousOn (isOpen_euclideanBall z ρ) (hw.mono hInner).abs
    (continuousOn_const (c := L)) (show ∀ᵐ y ∂volume.restrict (euclideanBall z ρ), |w y| ≤ L from by
      filter_upwards [hae', heq] with y hy hyeq
      rwa [← hyeq])
  have hmass : m.toReal = c * (2 * ρ) ^ d := by
    exact Algsuperdiff.StochasticProcess.Common.Regularity.Ported.volume_euclideanBall_toReal_eq_unit_mul_pow
      z (by positivity : 0 < 2 * ρ)
  have hread :
      m.toReal⁻¹ * (∫ y in U, u.toFun y ^ 2) =
        (c⁻¹ * (2 : ℝ)⁻¹ ^ d) * ((ρ ^ d)⁻¹ * ∫ y in U, u.toFun y ^ 2) := by
    rw [hmass, mul_pow, mul_inv, mul_inv, inv_pow (2 : ℝ)]
    ring
  refine (hpoint x hx).trans_eq ?_
  dsimp only [L, scale]
  rw [hread, Real.sqrt_mul (by positivity : 0 ≤ c⁻¹ * (2 : ℝ)⁻¹ ^ d)]
  ring

end SpontaneousStochasticity.Contain
