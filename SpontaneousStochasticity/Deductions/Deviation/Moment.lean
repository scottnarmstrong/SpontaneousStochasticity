module

public import SpontaneousStochasticity.Deductions.Deviation.Waves
import SpontaneousStochasticity.Sharp.Flip.Scale
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw

/-! # Mean square accuracy on the regular samples -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

open scoped BoundedContinuousFunction

abbrev regLaw (γ : ℝ) (P : ProbabilityMeasure (ShellSequence d)) :=
  P.toMeasure.comap ((↑) : OmegaReg d γ → ShellSequence d)

abbrev pairLaw (γ : ℝ) (P : ProbabilityMeasure (ShellSequence d)) :=
  P.toMeasure.comap ((↑) : regularPair d γ → ShellSequence d)

def side (b : Bool) (j : regularPair d γ) : OmegaReg d γ :=
  if b then ⟨flipZero j.1, j.2.2⟩ else ⟨j.1, j.2.1⟩

variable {P : ProbabilityMeasure (ShellSequence d)}

theorem full_subtype {A : Set (ShellSequence d)} (hA : MeasurableSet A)
    (hp : P.toMeasure A = 1) :
    MeasurePreserving ((↑) : A → ShellSequence d)
      (P.toMeasure.comap ((↑) : A → ShellSequence d)) P.toMeasure :=
  ⟨measurable_subtype_coe, (map_comap_subtype_coe hA _).trans
    (Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hA).2 hp))⟩

theorem reg_preserving (hP : ShellLaw d γ cstar P) :
    MeasurePreserving ((↑) : OmegaReg d γ → ShellSequence d) (regLaw γ P) P.toMeasure :=
  full_subtype (Model.omegaReg_measurableSet γ) (Model.omegaReg_measure_eq_one P hP)

/-- Translation and optional reversal of shell zero on the full pair event. -/
theorem stationary (hP : ShellLaw d γ cstar P)
    (hp : MeasurePreserving ((↑) : regularPair d γ → ShellSequence d)
      (pairLaw γ P) P.toMeasure) (b : Bool) (x : Vec d) :
    MeasurePreserving (fun j => Gauge.translateOmegaReg x (side b j))
      (pairLaw γ P) (regLaw γ P) := by
  apply (Cellprob.cellprob_measurePreserving_translateOmegaReg P hP x).comp
  have hv : MeasurePreserving (fun j => (side b j).val) (pairLaw γ P) P.toMeasure := by
    cases b
    · exact hp
    · exact (Elliptic.measurePreserving_flipZero hP).comp hp
  have hm : Measurable (side (γ := γ) (d := d) b) := hv.measurable.subtype_mk
  refine ⟨hm, (MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet γ)).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm, (reg_preserving hP).map_eq]
  exact hv.map_eq

theorem wave_continuous (i : Fin d) (n : ℝ) :
    Continuous (wave i n) := by
  let f : Vec d →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => Complex.exp ((↑(n * x i) : ℂ) * Complex.I), by fun_prop⟩ 2
    (fun x y => (dist_le_norm_add_norm _ _).trans (by
      simp only [ContinuousMap.coe_mk]
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num))
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (continuousAt_id (x := μ)) f

def loss (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) : ℝ :=
  ‖wave i n μ - (Real.exp (-(n^2)) : ℂ)‖ ^ 2

def cost (i : Fin d) (μ : ProbabilityMeasure (Vec d)) : ℝ :=
  detector i μ + 3 * (loss i 1 μ + loss i 2 μ)

theorem loss_mem (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    loss i n μ ∈ Icc (0 : ℝ) 4 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h := norm_sub_le (wave i n μ) (Real.exp (-(n^2)) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg n))
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add (wave_norm_le i n μ) he)) 2).trans
    (by norm_num)

theorem loss_cont (i : Fin d) (n : ℝ) : Continuous (loss i n) :=
  ((wave_continuous i n).sub continuous_const).norm.pow 2

theorem cost_cont (i : Fin d) : Continuous (cost i) :=
  (detector_continuous i).add (continuous_const.mul ((loss_cont i 1).add (loss_cont i 2)))

theorem cost_mem (i : Fin d) (μ : ProbabilityMeasure (Vec d)) :
    cost i μ ∈ Icc (0 : ℝ) 25 := by
  unfold cost
  constructor <;> linarith [(detector_mem i μ).1, (detector_mem i μ).2,
    (loss_mem i 1 μ).1, (loss_mem i 1 μ).2, (loss_mem i 2 μ).1, (loss_mem i 2 μ).2]

/-- The absolute first variation is bounded by the detector plus the two quadratic losses. -/
theorem linear_le_cost (i : Fin d) (μ : ProbabilityMeasure (Vec d)) :
    |linear (wave i 1 μ) (wave i 2 μ)| ≤ cost i μ := by
  rw [cost, wave_detector]
  have h := remainder (wave i 1 μ) _ (wave_norm_le i 2 μ)
  unfold loss
  norm_num at h ⊢
  linarith [abs_sub_abs_le_abs_sub (linear (wave i 1 μ) (wave i 2 μ))
    (cubic (wave i 1 μ) (wave i 2 μ)), abs_sub_comm (linear (wave i 1 μ) (wave i 2 μ))
    (cubic (wave i 1 μ) (wave i 2 μ))]

def budget (C γ : ℝ) := (72 * C^2 + 4) * γ * gaussianLogScale γ ^ 9

/-- On the exceptional set the squared error is at most four. -/
theorem mean_loss [MeasurableSpace (ProbabilityMeasure (Vec d))]
    [BorelSpace (ProbabilityMeasure (Vec d))] (hP : ShellLaw d γ cstar P) (hg : 0 < γ ∧ γ ≤ 1/32)
    (i : Fin d) {n : ℝ} (hn : n ∈ ({1, 2} : Set ℝ))
    {L : OmegaReg d γ → ProbabilityMeasure (Vec d)} (hm : Measurable L)
    {C : ℝ} {E : Set (ShellSequence d)} (hE : MeasurableSet E)
    (hp : ENNReal.ofReal (1 - Real.exp (-gaussianLogScale γ)) ≤ P.toMeasure E)
    (good : ∀ j : OmegaReg d γ, j.val ∈ E →
      boundedLipschitzDist (L j) (normal d) ≤ C * gaussianError γ (gaussianLogScale γ)) :
    (∫ j, loss i n (L j) ∂regLaw γ P) ≤ budget C γ := by
  let : IsProbabilityMeasure (regLaw γ P) := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  let l := gaussianLogScale γ
  have hl : 1 ≤ l := gaussianLogScale_ge_one γ
  have hlp : 0 < l := gaussianLogScale_pos γ
  have hex : Real.exp (-l) ≤ γ := by
    rw [← Real.le_log_iff_exp_le hg.1]
    unfold l gaussianLogScale
    linarith [neg_le_abs (Real.log γ)]
  let A := ((↑) : OmegaReg d γ → ShellSequence d) ⁻¹' E
  have ha := hE.preimage (measurable_subtype_coe (p := fun j => j ∈ OmegaReg d γ))
  have hbad : (regLaw γ P).real Aᶜ ≤ γ := by
    rw [probReal_compl_eq_one_sub ha, measureReal_def, (reg_preserving hP).measure_preimage hE.nullMeasurableSet]
    have h := ENNReal.toReal_mono (measure_ne_top P.toMeasure E) hp
    rw [ENNReal.toReal_ofReal (by linarith [hg.2])] at h
    linarith
  let B := (6 * (C * gaussianError γ l)) ^ 2
  have hi : Integrable (fun j => loss i n (L j)) (regLaw γ P) :=
    Integrable.of_bound ((loss_cont i n).measurable.comp hm).aestronglyMeasurable 4
      (ae_of_all _ fun j => by simpa [abs_of_nonneg (loss_mem i n (L j)).1] using
        (loss_mem i n (L j)).2)
  have hi' := (integrable_const (μ := regLaw γ P) (4 : ℝ)).indicator ha.compl
  calc
    _ ≤ ∫ j, B + Aᶜ.indicator (fun _ => (4 : ℝ)) j ∂regLaw γ P := by
      apply integral_mono hi ((integrable_const _).add hi')
      intro j
      change loss i n (L j) ≤ B + Aᶜ.indicator (fun _ => (4 : ℝ)) j
      by_cases hj : j ∈ A
      · simp only [indicator_of_notMem (notMem_compl_iff.mpr hj), add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) ((wave_close i hn _).trans
          (mul_le_mul_of_nonneg_left (good j hj) (by norm_num))) 2
      · rw [indicator_of_mem (mem_compl hj)]
        exact (loss_mem i n (L j)).2.trans (le_add_of_nonneg_left (sq_nonneg _))
    _ = B + (regLaw γ P).real Aᶜ * 4 := by
      rw [integral_add (integrable_const _) hi', integral_const, probReal_univ, one_smul,
        integral_indicator ha.compl, setIntegral_const, smul_eq_mul]
    _ ≤ budget C γ := by
      have hb : B = 72 * C^2 * γ * l^9 := by
        unfold B gaussianError
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by change 0 ≤ γ * (l + l); exact mul_nonneg hg.1.le (by positivity))]
        change 6^2 * (C^2 * ((l^4)^2 * (γ * (l+l)))) = _
        ring
      rw [hb]
      unfold budget
      change _ ≤ (72 * C^2 + 4) * γ * l^9
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 9)) hg.1.le]

end
end SpontaneousStochasticity.Deductions.Deviation
