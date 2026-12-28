module

public import SpontaneousStochasticity.Deductions.Signal.LowerBound
public import SpontaneousStochasticity.Deductions.Signal.Moments
public import SpontaneousStochasticity.TranslationSpectral.ShellConsequences

/-! # The two-frequency signal in Proposition 2.12 -/

public section

namespace SpontaneousStochasticity.Deductions.Signal

open Homogenization MeasureTheory Set Sharp Sharp.Spectrum PathResults TranslationSpectral
open BoundedContinuousFunction
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {R t : ℝ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem real_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (h₄ : Integrable (fun x => |f x|^4) μ) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hf).2
  exact integrable_norm_pow_of_le hf (by decide : 2 ≤ 4) (by simpa only [Real.norm_eq_abs] using h₄)

private theorem drift_shift_ae (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    (i : Fin d) (y : Vec d) :
    (shellEuclideanTranslation hP (HilbertVec.ofVec y) (driftL2 hP hd i) :
      ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun j => (Sharp.drift j y i : ℂ) := by
  change (shellTranslation hP y (driftL2 hP hd i) : ShellSequence d → ℂ) =ᵐ[P.toMeasure] _
  exact (ae_shellTranslation hP y _).trans
    (((Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp
      (ae_driftL2 hP hd i)).mono fun j hj => by
        simpa only [Function.comp_apply, drift_translate, zero_add] using hj)

private theorem weighted_pairing (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    (i : Fin d) (hR : 0 < R) (ht : 0 < t)
    (g : Lp ℂ 2 P.toMeasure) :
    (∫ j, conj (g j) * (averageDrift i R t j : ℂ) ∂P.toMeasure) =
      ∫ y : Vec d, (kappa i R t y : ℂ) *
        ⟪g, shellEuclideanTranslation hP (HilbertVec.ofVec y) (driftL2 hP hd i)⟫ := by
  let μ := P.toMeasure
  let k := kappa i R t
  let G (p : ShellSequence d × Vec d) := conj (g p.1) * (Sharp.drift p.1 p.2 i : ℂ)
  have hg := Lp.memLp g
  have hc : MemLp (fun j => conj (g j)) 2 μ :=
    hg.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hdLp (y : Vec d) : MemLp (fun j => (Sharp.drift j y i : ℂ)) 2 μ :=
    MemLp.ae_eq (drift_shift_ae hP hd i y)
      (Lp.memLp (shellEuclideanTranslation hP (HilbertVec.ofVec y) (driftL2 hP hd i)))
  have hj (y : Vec d) : Integrable (fun j => G (j,y)) μ := hc.integrable_mul (hdLp y)
  let A := ∫ j, ‖g j‖^2 ∂μ
  let B := ∫ j, |Sharp.drift j 0 i|^2 ∂μ
  have h₂ : Integrable (fun j => |Sharp.drift j 0 i|^2) μ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (hdLp 0).integrable_norm_pow' (p := 2)
  have hM (y : Vec d) : (∫ j, ‖G (j,y)‖ ∂μ) ≤ (A+B)/2 := by
    obtain ⟨hy, he⟩ := stationary_moment hP i 2 h₂ y
    have hg₂ : Integrable (fun j => ‖g j‖^2) μ := hg.integrable_norm_pow'
    have h := integral_mono (hj y).norm ((hg₂.add hy).div_const 2) (fun j => by
      simp only [G, Pi.add_apply, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_nonneg (‖g j‖ - |Sharp.drift j y i|)])
    have he' : (∫ j, |Sharp.drift j y i|^2 ∂μ) = B := he
    simpa only [Pi.add_apply, integral_div, integral_add hg₂ hy, he', A] using h
  have hm : AEStronglyMeasurable G (μ.prod (volume : Measure (Vec d))) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)).mul (measurable_drift_joint i).complex_ofReal.aestronglyMeasurable
  have hi := weighted_product (kappa_bound i hR ht).1 hm hj hM
  calc
    _ = ∫ j, ∫ y : Vec d, k y • G (j,y) ∂volume ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun j => by
        change conj (g j) * Complex.ofReal (∫ y : Vec d, k y * Sharp.drift j y i) = _
        rw [← integral_complex_ofReal, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp only [G, k, Complex.real_smul, Complex.ofReal_mul]; ring
    _ = ∫ y : Vec d, ∫ j, k y • G (j,y) ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [Complex.real_smul, integral_const_mul, L2.inner_def]
        congr 1
        apply integral_congr_ae
        filter_upwards [drift_shift_ae hP hd i y] with j hj
        rw [RCLike.inner_apply', hj]

private theorem averageDrift_representation (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    (i : Fin d) (hR : 0 < R) (ht : 0 < t)
    (hW : MemLp (fun j => (averageDrift i R t j : ℂ)) 2 P.toMeasure) :
    hW.toLp _ = ∫ y : HilbertVec d,
      (kappa i R t (WithLp.ofLp y) : ℂ) • shellEuclideanTranslation hP y (driftL2 hP hd i) := by
  let E := HilbertVec d
  let φ (y : E) := (kappa i R t (WithLp.ofLp y) : ℂ)
  let f := driftL2 hP hd i
  have hφ : Integrable φ :=
    (PiLp.volume_preserving_ofLp _).integrable_comp_of_integrable (kappa_bound i hR ht).1.ofReal
  have hF : Integrable (fun y : E => φ y • shellEuclideanTranslation hP y f) :=
    hφ.smul_bdd ‖f‖ (continuous_shellEuclideanTranslation hP f).aestronglyMeasurable
      (ae_of_all _ fun y => (LinearIsometryEquiv.norm_map _ _).le)
  apply ext_inner_left ℂ
  intro g
  rw [← integral_inner hF]
  simp_rw [inner_smul_right]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Vec d))]
  have hh : ⟪g, hW.toLp _⟫ = ∫ j, conj (g j) * (averageDrift i R t j : ℂ) ∂P.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW.coeFn_toLp] with j hj
    rw [RCLike.inner_apply', hj]
  rw [hh]
  exact weighted_pairing hP hd i hR ht g

private theorem inner_eq_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : Lp ℂ 2 μ}
    {f : X → ℝ} (hf : (g : X → ℂ) =ᵐ[μ] fun x => (f x : ℂ)) :
    ‖g‖^2 = ∫ x, |f x|^2 ∂μ := by
  have h : ⟪g, g⟫ = (↑(∫ x, |f x|^2 ∂μ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [RCLike.inner_apply', hx, sq_abs]
    simp
    ring
  calc
    ‖g‖^2 = (⟪g, g⟫ : ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    _ = _ := by rw [h, Complex.ofReal_re]

private theorem spectral_second_moment (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    (i : Fin d) (hR : R ∈ Ico (1 : ℝ) 3) (ht : 0 < t)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hW : MemLp (fun j => (averageDrift i R t j : ℂ)) 2 P.toMeasure)
    (hc : ∃ hm : MemLp (multiplier i R t) 2
        (shellSpectralMeasure hP (driftL2 hP hd i) : Measure (HilbertVec d)),
      shellSpectralApply hP (driftL2 hP hd i) _ hm =
        ∫ y : HilbertVec d, (kappa i R t (WithLp.ofLp y) : ℂ) •
          shellEuclideanTranslation hP y (driftL2 hP hd i))
    (hw : Integrable (fun ξ : HilbertVec d => (ξ i)^2 * Real.exp (-18 * ‖ξ‖^2))
      (shellSpectralMeasure hP (driftL2 hP hd i) : Measure (HilbertVec d)))
    (hwlow : c₀ ≤ ∫ ξ : HilbertVec d, (ξ i)^2 * Real.exp (-18 * ‖ξ‖^2)
      ∂(shellSpectralMeasure hP (driftL2 hP hd i) : Measure (HilbertVec d))) :
    (2*c₀*t)^2 ≤ (∫ j, |Sharp.drift j 0 i|^2 ∂P.toMeasure) *
      ∫ j, |averageDrift i R t j|^2 ∂P.toMeasure := by
  let f := driftL2 hP hd i
  let W := hW.toLp _
  let ν : Measure (HilbertVec d) := shellSpectralMeasure hP f
  let m := multiplier i R t
  let w (ξ : HilbertVec d) := (ξ i)^2 * Real.exp (-18 * ‖ξ‖^2)
  have hr := zero_lt_one.trans_le hR.1
  obtain ⟨hm, he⟩ := hc
  have hWm : W = shellSpectralApply hP f m hm :=
    (averageDrift_representation hP hd i hr ht hW).trans he.symm
  have heq : ⟪f, W⟫ = ∫ ξ, m ξ ∂ν := by
    rw [hWm]
    exact inner_unitarySpectralApply (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) f m hm
  have hm' : Integrable (symbol i R t) ν := by
    exact (hm.integrable (by norm_num)).re.congr
      (ae_of_all _ fun ξ => by
        change (multiplier i R t ξ).re = _
        rw [multiplier_eq i hr ht, Complex.ofReal_re])
  have heqr : (⟪f, W⟫ : ℂ).re = ∫ ξ, symbol i R t ξ ∂ν := by
    rw [heq]
    simp_rw [m, multiplier_eq i hr ht]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hlow : 2*c₀*t ≤ (⟪f, W⟫ : ℂ).re := calc
    _ = 2*t*c₀ := by ring
    _ ≤ 2*t*∫ ξ, w ξ ∂ν := mul_le_mul_of_nonneg_left hwlow (by positivity)
    _ = ∫ ξ, 2*t*w ξ ∂ν := (integral_const_mul _ _).symm
    _ ≤ _ := by
      rw [heqr]
      exact integral_mono (hw.const_mul _) hm' (symbol_lower i · hR ht)
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 2*c₀*t)
    (hlow.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm f W))) 2
  refine hl.trans_eq ?_
  rw [mul_pow]
  change ‖driftL2 hP hd i‖^2 * ‖hW.toLp _‖^2 = _
  rw [inner_eq_moment (ae_driftL2 hP hd i), inner_eq_moment hW.coeFn_toLp]

/-- The first absolute moment of the two-frequency signal in Proposition 2.12,
using the velocity estimate and clause (iv) of the translation spectral lemma. -/
theorem signal (hvelocity : shellVelocityStmt)
    (hconvolution : ∀ {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d γ cstar P) (f : Lp ℂ 2 P.toMeasure)
      (φ : EuclideanSpace ℝ (Fin d) → ℂ), Integrable φ →
      ∃ hm : MemLp (fun ξ => ∫ x, φ x * innerProbChar x ξ) 2
        (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))),
        shellSpectralApply hP f _ hm = ∫ x, φ x • shellEuclideanTranslation hP x f) :
    signalStmt := by
  intro d hd cstar hc
  obtain ⟨C, hC, hvelocity⟩ := hvelocity d hd
  obtain ⟨c₀, hc₀, hvelocity⟩ := hvelocity cstar hc
  let K := (2*c₀)^2/(C+1)
  let L := C*costBound^4
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity [costBound_pos]
  refine ⟨Real.sqrt (K^3/L), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro γ _ P hP i R t hR ht
  have hr : 0 < R := zero_lt_one.trans_le hR.1
  have hd' : 1 ≤ d := by omega
  obtain ⟨hf, hf₄, hw, hwl⟩ := hvelocity γ P hP i
  let W := averageDrift i R t
  let f (j : ShellSequence d) := Sharp.drift j 0 i
  let μ := P.toMeasure
  have hf₂ := real_memLp_two (measurable_drift_fixed 0 i).aestronglyMeasurable hf
  have hWm : AEStronglyMeasurable W μ := (measurable_averageDrift i R t).aestronglyMeasurable
  obtain ⟨hW₄, hWb⟩ := averageDrift_fourth hP i hr ht hf
  have hW₂ := real_memLp_two hWm hW₄
  have hWc : MemLp (fun j => (W j : ℂ)) 2 μ :=
    hW₂.continuousLinearMap_comp Complex.ofRealCLM
  let φ (y : HilbertVec d) := (kappa i R t (WithLp.ofLp y) : ℂ)
  have hφ : Integrable φ :=
    (PiLp.volume_preserving_ofLp _).integrable_comp_of_integrable (kappa_bound i hr ht).1.ofReal
  have htransform (ξ : HilbertVec d) : (∫ x, φ x * innerProbChar x ξ) = multiplier i R t ξ :=
    ((PiLp.volume_preserving_toLp (Fin d)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Vec d)) (fun x => φ x * innerProbChar x ξ)).symm
  have hconv := hconvolution hP (driftL2 hP hd' i) φ hφ
  simp_rw [htransform] at hconv
  have hbound := spectral_second_moment hP hd' i hR ht hc₀ hWc hconv hw hwl
  have hfbound : (∫ j, |f j|^2 ∂μ) ≤ C+1 := by
    have hs : ∀ j, |f j|^2 ≤ |f j|^4 + 1 := fun j => by nlinarith [sq_nonneg (|f j|^2 - 1)]
    calc
      _ ≤ ∫ j, |f j|^4 + 1 ∂μ := integral_mono
        (by simpa only [Real.norm_eq_abs] using hf₂.integrable_norm_pow' (p := 2))
          (hf.add (integrable_const 1)) hs
      _ ≤ _ := by rw [integral_add hf (integrable_const 1), integral_const]; simpa using hf₄
  let M (n : ℕ) := ∫ j, |W j|^n ∂μ
  have hM (n : ℕ) : 0 ≤ M n := integral_nonneg fun _ => by positivity
  have hM₂ : K*t^2 ≤ M 2 := by
    have hh := hbound.trans (mul_le_mul_of_nonneg_right hfbound (hM 2))
    unfold K
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < C+1)]
    convert hh using 1 <;> ring
  have hM₄ : M 4 ≤ L*t^4 := calc
    _ ≤ (costBound*t)^4 * ∫ j, |f j|^4 ∂μ := hWb
    _ ≤ (costBound*t)^4*C := mul_le_mul_of_nonneg_left hf₄ (by positivity)
    _ = _ := by unfold L; ring
  have hinter : (M 2)^3 ≤ (M 1)^2 * M 4 := by
    simpa only [M, pow_one] using moment_interpolation hWm hW₄
  have hpower : (K*t^2)^3 ≤ (M 1)^2 * (L*t^4) :=
    (pow_le_pow_left₀ (by positivity) hM₂ 3).trans
      (hinter.trans (mul_le_mul_of_nonneg_left hM₄ (sq_nonneg (M 1))))
  have hroot : Real.sqrt (K^3/L)*t ≤ M 1 := by
    apply le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (hM 1)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hL]
    apply le_of_mul_le_mul_right _ (pow_pos ht 4)
    convert hpower using 1 <;> ring
  have hs := signal_eq_averageDrift hP hd' i hr ht
  refine ⟨(hW₂.integrable (by norm_num)).congr hs.symm, ?_⟩
  calc
    _ ≤ M 1 := hroot
    _ = _ := by
      simp only [M, pow_one]
      exact integral_congr_ae (hs.symm.fun_comp abs)

end

end SpontaneousStochasticity.Deductions.Signal
