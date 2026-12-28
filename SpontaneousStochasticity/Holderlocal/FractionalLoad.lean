module

public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.Sobolev.Fractional.EuclideanWsp
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.Regularity.HolderGagliardoRadial

/-! # The fractional load at the cutoff scale

The squared kernel is bounded by an integrable radial kernel with a fixed
gap of one half from the critical singularity, uniformly for `β ≤ 1/4`.
-/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory
open Algsuperdiff.Section4 Support Provider.Regularity
open scoped ENNReal

variable {d : ℕ}

private noncomputable abbrev halfOrder : FractionalOrder := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev exponentTwo : FiniteLpExponent := ⟨2, by norm_num, by norm_num⟩

private theorem load_kernel_sq_le [NeZero d] {β K R : ℝ} (hβ : β ≤ 1 / 4) (hK : 0 ≤ K)
    {F : Vec d → Vec d} (x y : Vec d)
    (hF : euclideanNorm (F x - F y) ≤ K * euclideanDist x y ^ (1 - β))
    (hR : euclideanDist x y ≤ R) :
    ‖cubeEuclideanWspKernel halfOrder exponentTwo F (x, y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (K ^ 2 * R ^ (1 / 2 - 2 * β)) *
        ‖x - y‖ₑ ^ (-((d : ℝ) - 1 / 2)) := by
  by_cases hxy : x = y
  · subst y
    simp [cubeEuclideanWspKernel_apply, halfOrder, exponentTwo]
  let t := euclideanDist x y
  have hnorm : t = ‖HilbertVec.ofVec (x - y)‖ := euclideanNorm_eq_norm_ofVec _
  have ht : 0 < t := by
    rw [hnorm]
    exact (norm_pos_iff.mpr (fun h => hxy (sub_eq_zero.mp
      (by simpa only [HilbertVec.toVec_ofVec, show HilbertVec.toVec (0 : HilbertVec d) = 0 from rfl] using congrArg HilbertVec.toVec h))))
  have hdist : ‖x - y‖ ≤ t := hnorm ▸ HilbertVec.norm_le_norm_ofVec _
  have hs : (0 : ℝ) ≤ 1 / 2 - 2 * β := by linarith
  have hp := Real.rpow_le_rpow ht.le hR hs
  have hc : ‖cubeEuclideanWspKernel halfOrder exponentTwo F (x, y)‖ ≤
      t ^ (-(1 / 2 + (d : ℝ) / 2)) * (K * t ^ (1 - β)) := by
    rw [norm_cubeEuclideanWspKernel]
    change t ^ (-((1 : ℝ) / 2 + (d : ℝ) / (2 : ℝ≥0∞).toReal)) *
        euclideanNorm (F x - F y) ≤ _
    rw [ENNReal.toReal_ofNat]
    exact mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg ht.le _)
  have he :
      (t ^ (-(1 / 2 + (d : ℝ) / 2)) * (K * t ^ (1 - β))) ^ (2 : ℝ) =
        K ^ 2 * (t ^ (1 / 2 - 2 * β) * t ^ (-((d : ℝ) - 1 / 2))) := by
    rw [show t ^ (-(1 / 2 + (d : ℝ) / 2)) * (K * t ^ (1 - β)) =
      K * (t ^ (-(1 / 2 + (d : ℝ) / 2)) * t ^ (1 - β)) by ring]
    rw [Real.mul_rpow hK (by positivity), ← Real.rpow_add ht, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht, Real.rpow_two]
    congr 2
    ring
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hmono : ENNReal.ofReal t ^ (-((d : ℝ) - 1 / 2)) ≤
      ‖x - y‖ₑ ^ (-((d : ℝ) - 1 / 2)) := by
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos ht,
      ENNReal.ofReal_rpow_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hdist (by linarith))
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hc (by norm_num))).trans ?_
  rw [he, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos ht]
  apply mul_le_mul'
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (sq_nonneg K))
  · exact hmono

private theorem load_kernel_measurable {A : Set (Vec d)} (hA : MeasurableSet A)
    {F : Vec d → Vec d} (hF : ContinuousOn F A) :
    AEStronglyMeasurable (cubeEuclideanWspKernel halfOrder exponentTwo F)
      (normalizedGagliardoMeasureOn A) := by
  rw [normalizedGagliardoMeasureOn_def, normalizedVolumeMeasureOn_def,
    Measure.prod_smul_left, Measure.prod_restrict]
  refine AEStronglyMeasurable.smul_measure ?_ _
  have hof : Continuous (HilbertVec.ofVec : Vec d → HilbertVec d) :=
    PiLp.continuous_toLp 2 _
  have hdist : Continuous (fun z : Vec d × Vec d => euclideanDist z.1 z.2) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact ((hof.comp continuous_fst).sub (hof.comp continuous_snd)).norm
  have h₁ : ContinuousOn (fun z : Vec d × Vec d => F z.1) (A ×ˢ A) :=
    hF.comp continuous_fst.continuousOn (fun (z : Vec d × Vec d) hz =>
    (hz : z.1 ∈ A ∧ z.2 ∈ A).1)
  have h₂ : ContinuousOn (fun z : Vec d × Vec d => F z.2) (A ×ˢ A) :=
    hF.comp continuous_snd.continuousOn (fun (z : Vec d × Vec d) hz =>
    (hz : z.1 ∈ A ∧ z.2 ∈ A).2)
  exact (hdist.measurable.pow measurable_const).aestronglyMeasurable.smul
    ((hof.comp_continuousOn (h₁.sub h₂)).aestronglyMeasurable
      (hA.prod hA))

private theorem load_kernel_integral_le [NeZero d] {A : Set (Vec d)}
    {F : Vec d → Vec d} {β K r : ℝ} (hβ : β ≤ 1 / 4) (hK : 0 ≤ K) (hr : 0 < r)
    (hA : MeasurableSet A) (hA₀ : volume A ≠ 0) (hAtop : volume A ≠ ⊤)
    (hball : ∀ x ∈ A, A ⊆ Metric.ball x r)
    (hF : ∀ x ∈ A, ∀ y ∈ A,
      euclideanNorm (F x - F y) ≤ K * euclideanDist x y ^ (1 - β)) :
    ∫⁻ z, ‖cubeEuclideanWspKernel halfOrder exponentTwo F z‖ₑ ^ (2 : ℝ)
        ∂normalizedGagliardoMeasureOn A ≤
      ENNReal.ofReal (K ^ 2 * ((d : ℝ) * r) ^ (1 / 2 - 2 * β)) *
      ENNReal.ofReal (radialKernelConst d ((d : ℝ) - 1 / 2) * r ^ (1 / 2 : ℝ)) := by
  let b := (d : ℝ) - 1 / 2
  let B := ENNReal.ofReal (K ^ 2 * ((d : ℝ) * r) ^ (1 / 2 - 2 * β))
  let M := ENNReal.ofReal (radialKernelConst d b * r ^ (1 / 2 : ℝ))
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hb : 0 < b := by dsimp [b]; linarith
  have hbd : b < (d : ℝ) := by dsimp [b]; linarith
  have hmeas : Measurable (fun z : Vec d × Vec d => ‖z.1 - z.2‖ₑ ^ (-b)) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_fst.sub measurable_snd).enorm
  have hrad {x : Vec d} (hx : x ∈ A) :
      ∫⁻ y in A, ‖x - y‖ₑ ^ (-b) ∂volume ≤ M := by
    have h := lintegral_enorm_sub_rpow_neg_le_of_subset_ball (hball x hx) hr hb hbd
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, show (d : ℝ) + -b = 1 / 2 by simp [b]] at h
    exact h
  have hpair (z : Vec d × Vec d) (hz : z ∈ A ×ˢ A) :
      ‖cubeEuclideanWspKernel halfOrder exponentTwo F z‖ₑ ^ (2 : ℝ) ≤ B *
        ‖z.1 - z.2‖ₑ ^ (-b) := by
    refine load_kernel_sq_le hβ hK z.1 z.2 (hF _ hz.1 _ hz.2) ?_
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    apply (HilbertVec.norm_ofVec_le_mul_norm _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← dist_eq_norm, dist_comm]
    exact (hball z.1 hz.1 hz.2).le
  rw [normalizedGagliardoMeasureOn_def, normalizedVolumeMeasureOn_def,
    Measure.prod_smul_left, Measure.prod_restrict, lintegral_smul_measure]
  calc
    _ ≤ (volume A)⁻¹ * ∫⁻ z in A ×ˢ A, B * ‖z.1 - z.2‖ₑ ^ (-b)
          ∂(volume.prod volume) :=
      mul_le_mul' le_rfl (setLIntegral_mono' (hA.prod hA) hpair)
    _ = (volume A)⁻¹ * (B * ∫⁻ x in A, ∫⁻ y in A, ‖x - y‖ₑ ^ (-b) ∂volume ∂volume) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.prod_restrict,
        lintegral_prod _ hmeas.aemeasurable]
    _ ≤ (volume A)⁻¹ * (B * (M * volume A)) := by
      rw [← setLIntegral_const]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_mono' hA fun _ => hrad))
    _ = B * M := by
      rw [show (volume A)⁻¹ * (B * (M * volume A)) =
          ((volume A)⁻¹ * volume A) * (B * M) by ring, ENNReal.inv_mul_cancel hA₀ hAtop, one_mul]

/-- The load estimate, with the Euclidean difference quotient and normalized
volume in the first slot. -/
theorem holderlocal_fractional_load (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (z : Vec d) (β : ℝ), 0 < β → β ≤ 1 / 4 →
      ∀ (F : Vec d → Vec d),
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let K := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
        let kernel := cubeEuclideanWspKernel
          ⟨1 / 2, by constructor <;> norm_num⟩ ⟨2, by norm_num, by norm_num⟩ F
        ContinuousOn F (closure U) → K < ⊤ →
        MemLp kernel 2 (normalizedGagliardoMeasureOn U) ∧
          ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) / 2)) *
              eLpNorm kernel 2 (normalizedGagliardoMeasureOn U) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * K := by
  let b := (d : ℝ) - 1 / 2
  let A := radialKernelConst d b
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hA : 0 < A := radialKernelConst_pos (by dsimp [b]; linarith)
  refine ⟨3 * Real.sqrt ((d : ℝ) * A), by positivity, ?_⟩
  intro m z β hβ hβ₁ F U K kernel hcont hK
  let r : ℝ := (3 : ℝ) ^ (m + 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hU : U = Metric.ball z (r / 2) := Classical.openCube_eq_supBall z hr
  have hmeas : MeasurableSet U := hU ▸ Metric.isOpen_ball.measurableSet
  have hvol : volume U = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side z hr
  have hball : ∀ x ∈ U, U ⊆ Metric.ball x r := by
    intro x hx y hy
    rw [hU, Metric.mem_ball] at hx hy
    rw [Metric.mem_ball]
    have h := dist_triangle_right y x z
    linarith only [hx, hy, h]
  have hpoint (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) :
      euclideanNorm (F x - F y) ≤ K.toReal * euclideanDist x y ^ (1 - β) := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, euclideanNorm_eq_norm_ofVec,
        show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    have ht : 0 < euclideanDist x y := by
      rw [euclideanDist_eq_norm_sub_ofVec]
      have h := (HilbertVec.continuousLinearEquivVec d).symm.injective
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hxy (h he)))
    have hh : ENNReal.ofReal (euclideanNorm (F x - F y) /
        euclideanDist x y ^ (1 - β)) ≤ K := by
      unfold K Pairing.pairingHolderSeminormOn
      rw [euclideanNorm_eq_norm_ofVec]
      exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
        (le_iSup_of_le hxy le_rfl))))
    have he := ENNReal.toReal_mono hK.ne hh
    rw [ENNReal.toReal_ofReal (div_nonneg (by rw [euclideanNorm_eq_norm_ofVec]; exact norm_nonneg _)
      (Real.rpow_nonneg ht.le _))] at he
    exact (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mp he
  have hker : AEStronglyMeasurable kernel (normalizedGagliardoMeasureOn U) :=
    load_kernel_measurable hmeas (hcont.mono subset_closure)
  have hI := load_kernel_integral_le (F := F) hβ₁ ENNReal.toReal_nonneg hr hmeas
    (by rw [hvol]; positivity) (by rw [hvol]; exact ENNReal.ofReal_ne_top) hball hpoint
  have hscale : K.toReal ^ 2 * ((d : ℝ) * r) ^ (1 / 2 - 2 * β) *
        (A * r ^ (1 / 2 : ℝ)) ≤
      (Real.sqrt ((d : ℝ) * A) * K.toReal * r ^ (1 / 2 - β)) ^ 2 := by
    have hexp : 0 ≤ 1 / 2 - 2 * β := by linarith
    have hdp : (d : ℝ) ^ (1 / 2 - 2 * β) ≤ d := by
      calc
        _ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd (by linarith)
        _ = _ := Real.rpow_one _
    rw [Real.mul_rpow (by positivity) hr.le]
    calc
      _ = K.toReal ^ 2 * (d : ℝ) ^ (1 / 2 - 2 * β) * A *
          r ^ ((1 / 2 - 2 * β) + 1 / 2) := by rw [Real.rpow_add hr]; ring
      _ ≤ K.toReal ^ 2 * d * A * r ^ ((1 / 2 - 2 * β) + 1 / 2) := by
        gcongr
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (r ^ (1 / 2 - β)) 2, ← Real.rpow_mul hr.le]
        push_cast
        rw [show (1 / 2 - 2 * β) + 1 / 2 = (1 / 2 - β) * 2 by ring]
        ring
  let D := Real.sqrt ((d : ℝ) * A) * K.toReal * r ^ (1 / 2 - β)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hnorm : eLpNorm kernel 2 (normalizedGagliardoMeasureOn U) ≤ ENNReal.ofReal D := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hker,
      ENNReal.toReal_ofNat]
    have hI' : ∫⁻ w, ‖kernel w‖ₑ ^ (2 : ℝ) ∂normalizedGagliardoMeasureOn U ≤
        ENNReal.ofReal (D ^ 2) :=
      hI.trans (by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hscale)
    refine (ENNReal.rpow_le_rpow hI' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg D) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hD]
  have hmem : MemLp kernel 2 (normalizedGagliardoMeasureOn U) :=
    memLp_iff.mpr (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top)
  refine And.intro hmem ?_
  have hrpow : r ^ (1 / 2 - β) =
      (3 : ℝ) ^ ((m : ℝ) * (1 / 2 - β)) * (3 : ℝ) ^ (1 - 2 * β) := by
    dsimp [r]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    push_cast
    rw [show ((m : ℝ) + 2) * (1 / 2 - β) = (m : ℝ) * (1 / 2 - β) + (1 - 2 * β)
      by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  have hthree : (3 : ℝ) ^ (1 - 2 * β) ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  refine (mul_le_mul' le_rfl hnorm).trans ?_
  rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [D]
  rw [hrpow]
  calc
    _ = Real.sqrt ((d : ℝ) * A) * K.toReal *
        (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * (3 : ℝ) ^ (1 - 2 * β) := by
      rw [show (1 - β) * (m : ℝ) = (m : ℝ) / 2 + (m : ℝ) * (1 / 2 - β) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      ring
    _ ≤ Real.sqrt ((d : ℝ) * A) * K.toReal * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * 3 :=
      mul_le_mul_of_nonneg_left hthree (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.Holderlocal
