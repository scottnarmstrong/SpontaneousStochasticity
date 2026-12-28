module

public import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.Riesz.FourierIntegralL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Fourier convergence of cube-supported weakly convergent potentials -/

public section

namespace SpontaneousStochasticity.Deductions.StrongTrials

open CurrentOperatorLimit Filter FourierTransform Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

private theorem fourier_extension_bound {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    [IsFiniteMeasure (volume.restrict Q)] (f : ScalarL2 Q) :
    let F := fun x : E => Complex.ofReal (Q.indicator (⇑f) (WithLp.ofLp x))
    Integrable F ∧ (∀ ξ, ‖𝓕 F ξ‖ ≤ ‖f‖ * (volume Q).toReal ^ (1 / 2 : ℝ)) := by
  intro F
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hf : IntegrableOn (⇑f) Q volume := (Lp.memLp f).integrable (by norm_num)
  have hF : Integrable F := he.integrable_comp_of_integrable ((integrable_indicator_iff hQ).2 hf).ofReal
  refine ⟨hF, fun ξ => (VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar volume (innerₗ E) F ξ).trans ?_⟩
  have hnorm : (∫ x, ‖F x‖) = ∫ x in Q, ‖f x‖ := by
    change (∫ x, ‖Complex.ofReal (Q.indicator (⇑f) (e x))‖) = _
    rw [he.integral_comp' (fun x => ‖Complex.ofReal (Q.indicator (⇑f) x)‖),
      ← integral_indicator hQ]
    exact integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ Q <;> simp [hx])
  rw [hnorm, integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (Lp.aestronglyMeasurable f)
  have ht := ENNReal.toReal_mono (b := eLpNorm (⇑f) 2 (volume.restrict Q) *
      (volume.restrict Q Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
    (by
      apply ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
      rw [Measure.restrict_apply_univ]
      apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      simpa only [Measure.restrict_apply_univ] using
        (measure_ne_top (volume.restrict Q) Set.univ)) h
  convert ht using 1
  rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ← Lp.norm_def, Measure.restrict_apply_univ]
  norm_num

private theorem fourier_phase_pairing {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    [IsFiniteMeasure (volume.restrict Q)] (ξ : E) (f : ScalarL2 Q) (P : ℂ →L[ℝ] ℝ) :
    let phase (x : Vec d) := Complex.exp
      (↑(-2 * Real.pi * inner ℝ (WithLp.toLp 2 x : E) ξ) * Complex.I)
    P (𝓕 (fun x : E => Complex.ofReal (Q.indicator (⇑f) (WithLp.ofLp x))) ξ) =
      ∫ x in Q, f x * P (phase x) := by
  intro phase
  let e := MeasurableEquiv.toLp 2 (Vec d)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  have hphase (x : Vec d) : ‖phase x‖ = 1 := by
    simp [phase, Complex.norm_exp]
  have hcont : Continuous phase := by
    dsimp [phase]
    fun_prop
  have hi : Integrable (fun x => phase x * Complex.ofReal (Q.indicator (⇑f) x)) := by
    have hf := (fourier_extension_bound hQ f).1
    have h : Integrable (fun x => Complex.ofReal (Q.indicator (⇑f) x)) :=
      he.integrable_comp_of_integrable hf
    apply h.norm.mono' (hcont.aestronglyMeasurable.mul h.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖phase x * Complex.ofReal (Q.indicator (⇑f) x)‖ ≤ _
      rw [norm_mul, hphase, one_mul]
  change P (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
    (fun x : E => Complex.ofReal (Q.indicator (⇑f) (WithLp.ofLp x))) ξ) = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul, ← he.integral_comp', ← integral_indicator hQ]
  change P (∫ x, phase x * Complex.ofReal (Q.indicator (⇑f) x)) = _
  rw [← P.integral_comp_comm hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change P (phase x * Complex.ofReal (Q.indicator (⇑f) x)) = _
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_comm, ← Complex.real_smul,
        map_smul, smul_eq_mul]
    · simp [hx]

/-- On a bounded cube, the Fourier transforms of zero extensions of weakly
convergent loads converge almost everywhere and are uniformly bounded. -/
theorem fourier_weak_zero_extension {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    (hb : Bornology.IsBounded Q) (f : ℕ → ScalarL2 Q) (u : ScalarL2 Q)
    (hw : ∀ g : ScalarL2 Q, Tendsto (fun n => inner ℝ g (f n)) atTop (𝓝 (inner ℝ g u)))
    (C : ℝ) (hC : ∀ n, ‖f n‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ξ ∂(volume : Measure E),
      (∀ n, ‖(𝓕 (oplimitZeroExtendL2 hQ (f n))) ξ‖ ≤ B) ∧
      ‖(𝓕 (oplimitZeroExtendL2 hQ u)) ξ‖ ≤ B ∧
      Tendsto (fun n => (𝓕 (oplimitZeroExtendL2 hQ (f n))) ξ) atTop
        (𝓝 ((𝓕 (oplimitZeroExtendL2 hQ u)) ξ)) := by
  let : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  let F (v : ScalarL2 Q) (x : E) := Complex.ofReal (Q.indicator (⇑v) (WithLp.ofLp x))
  have hF (v : ScalarL2 Q) : ((𝓕 (oplimitZeroExtendL2 hQ v) : L²) : E → ℂ) =ᵐ[volume] 𝓕 (F v) := by
    have hv : (oplimitZeroExtendL2 hQ v : E → ℂ) =ᵐ[volume] F v :=
      oplimitZeroExtendL2_ae hQ v
    have hm : MemLp (F v) 2 volume := (Lp.memLp (oplimitZeroExtendL2 hQ v)).ae_eq hv
    have he : hm.toLp _ = oplimitZeroExtendL2 hQ v :=
      Lp.ext (hm.coeFn_toLp.trans hv.symm)
    rw [← he]
    exact Riesz.ae_fourier_memLp_two_of_integrable (fourier_extension_bound hQ v).1 hm
  let B := max C ‖u‖ * (volume Q).toReal ^ (1 / 2 : ℝ)
  refine ⟨B, mul_nonneg ((norm_nonneg u).trans (le_max_right _ _)) (by positivity), ?_⟩
  filter_upwards [ae_all_iff.2 (fun n => hF (f n)), hF u] with ξ hseq hu
  rw [hu]
  refine ⟨fun n => ?_, (fourier_extension_bound hQ u).2 ξ |>.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)), ?_⟩
  · rw [hseq n]
    exact ((fourier_extension_bound hQ (f n)).2 ξ).trans
      (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _)) (by positivity))
  · simp_rw [hseq]
    have hpart (P : ℂ →L[ℝ] ℝ) :
        Tendsto (fun n => P (𝓕 (F (f n)) ξ)) atTop (𝓝 (P (𝓕 (F u) ξ))) := by
      let g (x : Vec d) := P (Complex.exp
        (↑(-2 * Real.pi * inner ℝ (WithLp.toLp 2 x : E) ξ) * Complex.I))
      have hc : Continuous g := by
        dsimp [g]
        fun_prop
      have hb (x : Vec d) : ‖g x‖ ≤ ‖P‖ := (P.le_opNorm _).trans (by
        simp [Complex.norm_exp])
      have hg : MemLp g 2 (volume.restrict Q) :=
        MemLp.of_bound hc.aestronglyMeasurable _ (ae_of_all _ hb)
      have he (v : ScalarL2 Q) : P (𝓕 (F v) ξ) = inner ℝ (hg.toLp g) v := by
        rw [fourier_phase_pairing hQ ξ v P, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with x hx
        rw [Real.inner_apply, hx]
        exact mul_comm _ _
      simpa only [he] using hw (hg.toLp g)
    have hr := hpart Complex.reCLM
    have hi := hpart Complex.imCLM
    simpa only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, Complex.re_add_im] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul
          (tendsto_const_nhds (x := Complex.I)))

end SpontaneousStochasticity.Deductions.StrongTrials
