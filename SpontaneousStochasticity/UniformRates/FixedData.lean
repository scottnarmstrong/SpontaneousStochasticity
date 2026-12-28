module

public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Evaluation of the two uniform estimates on fixed bounded data -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)}

private theorem unit_factor (f : KilledBoundedLoad Q) :
    ∃ F : UnitLoad Q, f.1 = (eLpNorm f.1 ∞ (volume.restrict Q)).toReal • F.1.1 := by
  let m := volume.restrict Q
  let a := (eLpNorm f.1 ∞ m).toReal
  have ha : ENNReal.ofReal a = eLpNorm f.1 ∞ m := ENNReal.ofReal_toReal f.2.eLpNorm_ne_top
  by_cases h : a = 0
  · have hn : eLpNorm f.1 ∞ m = 0 := ha.symm.trans (by rw [h, ENNReal.ofReal_zero])
    have hf : f.1 = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr
      ((eLpNorm_eq_zero_iff (by simp : (∞ : ℝ≥0∞) ≠ 0)).mp hn)
    refine ⟨⟨f, hn.le.trans zero_le_one⟩, ?_⟩
    change f.1 = a • f.1
    rw [h, zero_smul, hf]
  have hp : 0 < a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
  let F : KilledBoundedLoad Q :=
    ⟨a⁻¹ • f.1, (f.2.const_smul a⁻¹).ae_eq (Lp.coeFn_smul a⁻¹ f.1).symm⟩
  have hF : eLpNorm F.1 ∞ m ≤ 1 := by
    change eLpNorm (⇑(a⁻¹ • f.1)) ∞ m ≤ 1
    rw [eLpNorm_congr_ae (Lp.coeFn_smul a⁻¹ f.1), eLpNorm_const_smul,
      ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      ENNReal.ofReal_inv_of_pos hp, ← ha]
    exact (ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).le
  refine ⟨⟨F, hF⟩, ?_⟩
  change f.1 = a • a⁻¹ • f.1
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

private theorem unit_inner_le (g : UnitLoad Q) (w : ScalarL2 Q) :
    ENNReal.ofReal |inner ℝ g.1.1 w| ≤ eLpNorm w 1 (volume.restrict Q) := by
  have h : ∀ᵐ x ∂volume.restrict Q, ‖g.1.1 x‖ₑ ≤ 1 := by
    have hg := g.2
    rw [eLpNorm_exponent_top g.1.2.aestronglyMeasurable] at hg
    exact (ae_le_eLpNormEssSup (f := g.1.1) (μ := volume.restrict Q)).mono
      fun _ hx => hx.trans hg
  rw [← Real.norm_eq_abs, ofReal_norm, L2.inner_def]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ lintegral_enorm_le_eLpNorm_one)
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  rw [Real.inner_apply, enorm_mul]
  exact mul_le_of_le_one_left' hx

/-- The L¹ norm of a square integrable output on a finite cube is the
supremum of its pairings with the full bounded unit ball. The sign of the
output attains the supremum. -/
theorem l1_eq_sup_inner [IsFiniteMeasure (volume.restrict Q)] (w : ScalarL2 Q) :
    eLpNorm w 1 (volume.restrict Q) =
      ⨆ g : UnitLoad Q, ENNReal.ofReal |inner ℝ g.1.1 w| := by
  let m := volume.restrict Q
  let s (x : Vec d) : ℝ := if 0 ≤ w x then 1 else -1
  have hs : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const (Lp.stronglyMeasurable w).measurable)
      measurable_const measurable_const
  have hnorm (x : Vec d) : ‖s x‖ = 1 := by
    unfold s
    split <;> simp
  have h₂ : MemLp s 2 m :=
    MemLp.of_bound hs.aestronglyMeasurable 1 (.of_forall fun x => (hnorm x).le)
  let g := h₂.toLp s
  have hae : ∀ᵐ x ∂m, ‖g x‖ = 1 :=
    h₂.coeFn_toLp.mono fun x hx => (congrArg norm hx).trans (hnorm x)
  have hg : MemLp g ∞ m :=
    memLp_top_of_bound (Lp.aestronglyMeasurable g) 1 (hae.mono fun _ hx => hx.le)
  have hu : eLpNorm g ∞ m ≤ 1 := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hae] with x hx
    rw [← ofReal_norm, hx, ENNReal.ofReal_one]
  have he : inner ℝ g w = ∫ x, ‖w x‖ ∂m := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change inner ℝ (g x) (w x) = _
    rw [Real.inner_apply, show g x = s x from hx, Real.norm_eq_abs]
    unfold s
    split
    · next h => rw [one_mul, abs_of_nonneg h]
    · next h => rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  refine le_antisymm (le_iSup_of_le (⟨⟨g, hg⟩, hu⟩ : UnitLoad Q) ?_)
    (iSup_le fun f => unit_inner_le f w)
  change eLpNorm w 1 m ≤ ENNReal.ofReal |inner ℝ g w|
  rw [he, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_enorm ((Lp.memLp w).integrable (by norm_num)),
    eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable w)]

variable [NeZero d] {γ : ℝ}

private theorem sample_smul (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : ShellSequence d)
    (z : Vec d) (r : ℝ) (ν lam : Ioi (0 : ℝ)) (a : ℝ) (f : ScalarL2 (openCube z r)) :
    killedResolventOnSamples hg j z r ν.2 lam.2.le (a • f) =
      a • killedResolventOnSamples hg j z r ν.2 lam.2.le f := by
  classical
  by_cases hj : j ∈ OmegaReg d γ
  · let w : OmegaReg d γ := ⟨j, hj⟩
    let hQ := killed_openCube_domain z r
    obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ ν.2
      (killed_anchoredStream_skew hg w) (killed_anchoredStream_continuous hg w).continuousOn
    have he (b : ScalarL2 (openCube z r)) :
        killedResolvent hg w z r ν.2 lam.2.le b =
          killedResolventLinear hQ ν.2 lam.2.le hEll b :=
      (killedResolventLinear_weak_iff hQ ν.2 lam.2.le hEll b _).mp
        ((killedResolvent_weak_iff hg w z r ν.2 lam.2.le b _).mpr rfl)
    simp only [killedResolventOnSamples, dite_eq_left hj]
    rw [he, he, map_smul]
  · simp only [killedResolventOnSamples, dite_eq_right hj, smul_zero]

private theorem weighted_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {Y : Ω → ℝ≥0∞} {A B D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : (∫⁻ j, Y j ∂P) ≤ ENNReal.ofReal D)
    (hx : ∀ j, ENNReal.ofReal (X j) ≤ ENNReal.ofReal (A * B) * Y j) :
    (∫⁻ j, ENNReal.ofReal (X j) ∂P) ≤ ENNReal.ofReal (D * A * B) := by
  refine (lintegral_mono hx).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show D * A * B = A * B * D by ring, ENNReal.ofReal_mul (mul_nonneg ha hb)]
  exact mul_le_mul_right hy _

private theorem scale_test {x a b : ℝ} {Y : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ENNReal.ofReal |x| ≤ Y) :
    ENNReal.ofReal |b * (a * x)| ≤ ENNReal.ofReal (a * b) * Y := by
  rw [show b * (a * x) = a * b * x by ring, abs_mul, abs_of_nonneg (mul_nonneg ha hb),
    ENNReal.ofReal_mul (mul_nonneg ha hb)]
  exact mul_le_mul_right hx _

private theorem fixed_gradient (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (M : ℕ+) (lam ν : Ioi (0 : ℝ)) (hν : ν.1 ≤ 1)
    (κ K : ℝ) (hp : gradientBound hg P M lam κ K) :
    let r := (3 : ℝ) ^ (M : ℕ)
    let Q := openCube (0 : Vec d) r
    ∀ f g : KilledBoundedLoad Q,
      let R (j : ShellSequence d) (b : KilledBoundedLoad Q) :=
        killedResolventOnSamples hg j 0 r ν.2 lam.2.le b.1
      (∫⁻ j, ENNReal.ofReal |ν.1 * inner ℝ
          (gradient (R (ShellField.negateSequence j) g)) (gradient (R j f))| ∂P.toMeasure) ≤
        ENNReal.ofReal (K * ν.1 ^ κ * (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
          (eLpNorm g.1 ∞ (volume.restrict Q)).toReal) := by
  intro r Q f g R
  let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
  let B := (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨u, hu⟩ := unit_factor f
  obtain ⟨v, hv⟩ := unit_factor g
  apply weighted_bound ha hb (hp ν hν)
  intro j
  let w := ShellField.negateSequence j
  change ENNReal.ofReal |ν.1 * inner ℝ
    (gradient (killedResolventOnSamples hg w 0 r ν.2 lam.2.le g.1))
    (gradient (killedResolventOnSamples hg j 0 r ν.2 lam.2.le f.1))| ≤ _
  rw [hu, hv, sample_smul hg w 0 r ν lam, sample_smul hg j 0 r ν lam,
    map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
    mul_left_comm ν.1 B, mul_left_comm ν.1 A]
  apply scale_test ha hb
  exact le_iSup_of_le u (le_iSup_of_le v le_rfl)

private theorem fixed_difference (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (M : ℕ+) (lam μ ν : Ioi (0 : ℝ))
    (hμ : μ ≤ ν) (hν : ν.1 ≤ 1) (κ K : ℝ) (hr : resolventBound hg P M lam κ K) :
    let r := (3 : ℝ) ^ (M : ℕ)
    let Q := openCube (0 : Vec d) r
    ∀ f g : KilledBoundedLoad Q,
      let R (j : ShellSequence d) (t : Ioi (0 : ℝ)) :=
        toL2 (killedResolventOnSamples hg j 0 r t.2 lam.2.le f.1)
      (∫⁻ j, ENNReal.ofReal |inner ℝ g.1 (R j μ - R j ν)| ∂P.toMeasure) ≤
        ENNReal.ofReal (K * ν.1 ^ κ * (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
          (eLpNorm g.1 ∞ (volume.restrict Q)).toReal) := by
  intro r Q f g R
  let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
  let B := (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨u, hu⟩ := unit_factor f
  obtain ⟨v, hv⟩ := unit_factor g
  apply weighted_bound ha hb (hr ν hν)
  intro j
  change ENNReal.ofReal |inner ℝ g.1
    (toL2 (killedResolventOnSamples hg j 0 r μ.2 lam.2.le f.1) -
      toL2 (killedResolventOnSamples hg j 0 r ν.2 lam.2.le f.1))| ≤ _
  rw [hu, hv, sample_smul hg j 0 r μ lam, sample_smul hg j 0 r ν lam,
    map_smul, map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
  apply scale_test ha hb
  refine (unit_inner_le v _).trans ?_
  exact le_iSup_of_le μ (le_iSup_of_le ν (le_iSup_of_le (show μ ≤ ν from hμ)
    (le_iSup_of_le (le_refl ν) (le_iSup_of_le u le_rfl))))

private theorem sample_measurable (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (z : Vec d) (r : ℝ) (lam t : Ioi (0 : ℝ)) (b : ScalarL2 (openCube z r)) :
    @Measurable (ShellSequence d) (ZeroTraceSobolev (openCube z r)) inferInstance
      (killedSobolevMeasurableSpace (openCube z r))
      (fun j => killedResolventOnSamples hg j z r t.2 lam.2.le b) := by
  let i (j : ShellSequence d) := (j, t, b)
  let R (p : ShellSequence d × Ioi (0 : ℝ) × ScalarL2 (openCube z r)) :=
    killedResolventOnSamples hg p.1 z r p.2.1.2 lam.2.le p.2.2
  have hi : Measurable i := measurable_id.prodMk (measurable_const (a := (t, b)))
  have hm : Measurable R := killedResolventOnSamples_measurable hg z r lam.2.le
  change Measurable (R ∘ i)
  exact hm.comp hi

/-- Fixed data and a fixed ordered viscosity pair inherit the sum estimate
of Proposition 2.5 with twice the common constant. -/
theorem signedBound_of_uniform (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (M : ℕ+) (lam : Ioi (0 : ℝ))
    (κ K : ℝ) (hK : 0 < K) (hp : gradientBound hg P M lam κ K)
    (hr : resolventBound hg P M lam κ K) :
    Interfaces.Common.signedResolventPairingBound hg P false M lam κ (2 * K) := by
  unfold Interfaces.Common.signedResolventPairingBound
  intro r Q f g μ ν hμ hν R F G
  have hm (t : Ioi (0 : ℝ)) (b : KilledBoundedLoad Q) : Measurable (fun j => R j t b) :=
    sample_measurable hg 0 r lam t b.1
  have hfm := gradient.continuous.measurable.comp (hm ν f)
  have hgm := gradient.continuous.measurable.comp ((hm ν g).comp ShellField.measurable_negateSequence)
  have hF : Measurable F :=
    continuous_abs.measurable.comp
      (((continuous_inner (𝕜 := ℝ)).measurable.comp (hgm.prodMk hfm)).const_mul ν.1)
  have hG : Measurable G :=
    continuous_abs.measurable.comp ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((measurable_const (a := g.1)).prodMk
        ((toL2.continuous.measurable.comp (hm μ f)).sub
          (toL2.continuous.measurable.comp (hm ν f)))))
  refine ⟨hF.aemeasurable, hG.aemeasurable, ?_⟩
  let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
  let B := (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  let D := K * ν.1 ^ κ * A * B
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg
    (mul_nonneg hK.le (Real.rpow_nonneg ν.2.le _)) ha) hb
  have hp' := fixed_gradient hg P M lam ν hν κ K hp f g
  have hr' := fixed_difference hg P M lam μ ν hμ hν κ K hr f g
  refine (add_le_add hp' hr').trans_eq ?_
  rw [← ENNReal.ofReal_add hD hD]
  change ENNReal.ofReal (D + D) = ENNReal.ofReal (2 * K * ν.1 ^ κ * A * B)
  unfold D
  congr 1
  ring

end SpontaneousStochasticity.UniformRates
