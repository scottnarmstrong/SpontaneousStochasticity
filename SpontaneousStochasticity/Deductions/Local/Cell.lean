module

public import SpontaneousStochasticity.UniformRates.Interfaces.Whitney
public import SpontaneousStochasticity.Deductions.Local.Moment
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.Shell.Restrictions

/-! # The measurable interior-cell majorant -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open ABKHomogenization Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form
open Bilinear CutoffRegularity Homogenization MeasureTheory Pairing PairingScaling Resolvent Set
open scoped ENNReal

open UniformRates BlockExpansion Algsuperdiff.Section3 Algsuperdiff.Section4.Support

private theorem scale_sq (β : ℝ) (n : ℤ) :
    (3 : ℝ) ^ (-2 * β * (n : ℝ)) = ((3 : ℝ) ^ (-β * (n : ℝ))) ^ 2 := by
  rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  ring

/-- Multiply the two equal bounds on the pair sizes, leaving the score
and the random factors in the extended nonnegative reals. -/
private theorem score_bound {K V s C T : ℝ} (hK : 0 < K) (hV : 0 ≤ V) (hs : 0 < s)
    (hC : 0 < C) (hT : 0 ≤ T) (β : ℝ) (n : ℤ) (H R : ℝ≥0∞) :
    let B := C * (1 + H.toReal) * T * (3 : ℝ) ^ (-β * (n : ℝ))
    ENNReal.ofReal (K * V * s * R.toReal * B * B) ≤
      ENNReal.ofReal (C ^ 2 * K * V * (3 : ℝ) ^ (-2 * β * (n : ℝ)) * s) *
        (R * ((1 + H) * ENNReal.ofReal T) ^ 2) := by
  intro B
  have he : K * V * s * R.toReal * B * B =
      (C ^ 2 * K * V * (3 : ℝ) ^ (-2 * β * (n : ℝ)) * s) *
        (R.toReal * ((1 + H.toReal) * T) ^ 2) := by
    rw [scale_sq]
    dsimp only [B]
    ring
  rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (show 0 ≤ 1 + H.toReal by positivity),
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one]
  gcongr <;> exact ENNReal.ofReal_toReal_le

/-- Proposition 2.5. On each cell a single measurable majorant works
for all unit loads, with a constant uniform above the discount floor. -/
theorem whitneyCell (pair : pairingStmt) (reg : Regularity) (size : Scaling)
    (shell : shellMomentsStmt) (hl : killedSkewResolventL2_linfStmt)
    (he : killedSkewResolventL2_energyStmt) (hnw : newtonian_fieldStmt) : whitneyCellStmt := by
  classical
  intro d _ hd cstar hcs Creg
  obtain ⟨hCreg, kC, C1, gS, hgS, hScap, hS⟩ := signed_pairs reg size hl he hnw d hd cstar hcs
  have hc : 0 < Creg := zero_lt_one.trans_le hCreg
  obtain ⟨gA, CA, hgA, _, hCA, hA⟩ := amplifier pair reg shell size d hd cstar hcs
  obtain ⟨_, gP, _, hgP, _, _, hpair⟩ := pair d cstar hcs hd Creg (reg d cstar hcs)
  refine ⟨min (min gS gA) gP, lt_min (lt_min hgS hgA) hgP,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hScap, ?_⟩
  intro γ hγ hsmall β
  have hsmallS := hsmall.trans ((min_le_left _ _).trans (min_le_left gS gA))
  have hsmallA := hsmall.trans ((min_le_left _ _).trans (min_le_right gS gA))
  have hγlt : γ < 1 := (hsmallS.trans hScap).trans_lt (by norm_num)
  obtain ⟨hβcap, hsigned⟩ := hS γ hγ hsmallS
  have hβ' : β < 1 / 2 := hβcap.trans_lt (by norm_num)
  have hβ : 0 ≤ β := mul_nonneg hc.le (Real.sqrt_nonneg _)
  refine ⟨hβcap, ?_⟩
  intro M l
  obtain ⟨CS, hCS, hsample⟩ := hsigned M l
  refine ⟨CA * CS ^ 2, by positivity, ?_⟩
  intro lam hlam P hP ν _ n z R Q Qz s Z hn hw χ K hK hχ hcχ hsub htest
  obtain ⟨hXm, hXt, hae⟩ := hsample lam hlam P hP ν n z hn hw
  obtain ⟨hm, _, _, _, hscale⟩ := hpair γ hγ (hsmall.trans (min_le_right _ _)) P hP n ν z
  let X := literalCutoffDepth hP ν C1 (1 - β) kC M 0
  let H := bilinear_shell_factor (γ := γ) n z s
  let T (j : ShellSequence d) := (3 : ℝ) ^ (β * (X j : ℝ) / 2)
  let Y₀ (j : ShellSequence d) := localPairingRandomScore hP Creg n ν z j * ((1 + H j) * ENNReal.ofReal (T j)) ^ 2
  have hHm : Measurable H :=
    Measurable.dite ((upperShellSize_measurable hγlt n z).mul measurable_const)
      measurable_const (Model.omegaReg_properties P hP).1
  have hTm : Measurable (fun j => ENNReal.ofReal (T j)) :=
    (Measurable.of_discrete
      (f := fun m : ℕ => ENNReal.ofReal ((3 : ℝ) ^ (β * (m : ℝ) / 2)))).comp hXm
  have hRm : Measurable (localPairingRandomScore hP Creg n ν z) :=
    hm.mono
      (Shell.restrictionSigma_le_ambient (Iic n) _) le_rfl
  have hYm : Measurable Y₀ := hRm.mul (((measurable_const.add hHm).mul hTm).pow_const _)
  -- The available moment estimate even allows the exponent βX in
  -- each factor. Use it by monotonicity, keeping βX/2 in the majorant.
  have hY : (∫⁻ j, Y₀ j ∂P.toMeasure) ≤ localPairingFourthMoment hP Creg n ν * ENNReal.ofReal CA := by
    refine le_trans ?_ (hA γ hγ hsmallA hβ' P hP n z ν X hXm hXt).2
    apply lintegral_mono
    intro j
    dsimp only [Y₀, T]
    apply mul_le_mul_right _ _
    apply pow_le_pow_left' _ _
    apply mul_le_mul_right _ _
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_self (mul_nonneg hβ (Nat.cast_nonneg _)) (by norm_num)))
  let L := CS ^ 2 * K * (volume Qz).toReal * (3 : ℝ) ^ (-2 * β * (n : ℝ))
  let Y (j : ShellSequence d) := ENNReal.ofReal (L * s) * Y₀ j
  have hs : 0 < s := (effectiveDiffusivity P hP n ν).property
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨Y, measurable_const.mul hYm, ?_, ?_⟩
  · filter_upwards [hae, hscale] with j hj hsc
    obtain ⟨hj, hp⟩ := hj
    intro f g
    let jreg : OmegaReg d γ := ⟨j, hj⟩
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    obtain ⟨u, F, hu, huc, hFc, huf, hNu⟩ := hp false f
    obtain ⟨v, G, hv, hvc, hGc, hvg, hNv⟩ := hp true g
    have hNu' := hNu.trans_lt ENNReal.ofReal_lt_top
    have hNv' := hNv.trans_lt ENNReal.ofReal_lt_top
    let κ := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hγ jreg)
    have hcoeff (adj : Bool) : coeff ν n adj j =
        fun x => ν.1 • (1 : Mat d) + if adj then -κ x else κ x := by
      funext x
      change ν.1 • (1 : Mat d) + signedSkew n adj jreg.1 x = _
      unfold signedSkew
      rw [Blocks.retainedShellSum_eq_abk_cutoff hγ jreg]
    have hforward : PairAt (coeff ν n false j) n β s u F := by
      refine ⟨huc, hFc, hNu', ?_⟩
      rw [hcoeff false]
      simpa only [Bool.false_eq_true, ite_false, one_smul] using huf
    have hadjoint : PairAt (coeff ν n true j) n β s v G := by
      refine ⟨hvc, hGc, hNv', ?_⟩
      rw [hcoeff true]
      simpa only [ite_true, neg_one_smul] using hvg
    have hbound := (hsc.2 u v F G χ hforward hadjoint hχ hcχ hsub).2
    have hfinite := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (htest.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_ne_top (r := s)))
      hNu'.ne) hNv'.ne) hsc.1.ne
    have hc₀ := ENNReal.toReal_mono hfinite hbound
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le] at hc₀
    let V := (volume Qz).toReal
    have hr : 0 < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
    have hV : 0 < V := by
      change 0 < (volume (openCube z ((3 : ℝ) ^ n))).toReal
      rw [Classical.volume_openCube_side z hr, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
      exact pow_pos hr _
    have hcell := mul_le_mul_of_nonneg_left hc₀ hV.le
    change V * |ν.1 * (V⁻¹ * ∫ x in Qz, χ x * vecDot (u.grad x) (v.grad x))| ≤ _ at hcell
    have hcancel (b : ℝ) : V * |ν.1 * (V⁻¹ * b)| = |ν.1 * b| := by
      conv_lhs => lhs; rw [← abs_of_pos hV]
      rw [← abs_mul]
      congr 1
      field_simp
    rw [hcancel] at hcell
    have hQU : Qz ⊆ U := by
      change openCube z ((3 : ℝ) ^ n) ⊆ openCube z ((3 : ℝ) ^ (n + 1))
      rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.ball_subset_ball
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
    have hμ := ae_mono (Measure.restrict_mono hQU (le_refl volume))
    have he : (∫ x in Qz, χ x * ((ν : ℝ) * inner ℝ
        (ZeroTraceSobolev.gradient (Z (ShellField.negateSequence j) g) x)
        (ZeroTraceSobolev.gradient (Z j f) x))) =
        ν.1 * (∫ x in Qz, χ x * vecDot (u.grad x) (v.grad x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hu.filter_mono hμ, hv.filter_mono hμ] with x hx hx'
      simp only [Bool.false_eq_true, ite_false, ite_true] at hx hx'
      rw [real_inner_comm, hx, hx']
      simp only [PiLp.inner_apply, Real.inner_apply, vecDot, Function.comp_apply]
      ring
    let K₀ := CS * (1 + (upperShellSize jreg n z).toReal / s) * T j * (3 : ℝ) ^ (-β * (n : ℝ))
    have ht : 0 ≤ T j := by dsimp only [T]; positivity
    have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
    have hnorm1 : (holderPairNorm n β s U u.toFun F).toReal ≤ K₀ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNu
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    have hnorm2 : (holderPairNorm n β s U v.toFun G).toReal ≤ K₀ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    have htest' : (pairingTestSize n χ).toReal ≤ K := by
      simpa only [ENNReal.toReal_ofReal hK.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top htest
    rw [he]
    have hprod :
        (pairingTestSize n χ).toReal * (volume Qz).toReal * s *
            (localPairingRandomScore hP Creg n ν z j).toReal *
            (holderPairNorm n β s U u.toFun F).toReal * (holderPairNorm n β s U v.toFun G).toReal ≤
          K * (volume Qz).toReal * s * (localPairingRandomScore hP Creg n ν z j).toReal *
            K₀ * K₀ := by
      gcongr
    have hH : (H j).toReal = (upperShellSize jreg n z).toReal / s := by
      simp only [H, bilinear_shell_factor, dite_eq_left hj, jreg, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), div_eq_mul_inv]
    have hb := score_bound hK (show 0 ≤ (volume Qz).toReal from ENNReal.toReal_nonneg)
      hs hCS ht β n (H j) (localPairingRandomScore hP Creg n ν z j)
    dsimp only at hb
    rw [hH] at hb
    refine (ENNReal.ofReal_le_ofReal (hcell.trans (le_trans ?_ hprod))).trans hb
    dsimp only [V]
    exact le_of_eq (by ring)
  · dsimp only [Y]
    rw [lintegral_const_mul _ hYm]
    refine (mul_le_mul_right hY _).trans_eq ?_
    rw [← mul_assoc, mul_right_comm (ENNReal.ofReal (L * s)), ← ENNReal.ofReal_mul (mul_nonneg hL hs.le)]
    congr 2
    dsimp only [L, β]
    ring

end SpontaneousStochasticity.Deductions.Local
