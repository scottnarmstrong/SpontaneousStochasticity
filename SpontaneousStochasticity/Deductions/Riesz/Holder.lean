module

public import SpontaneousStochasticity.Deductions.Riesz.Cube
public import SpontaneousStochasticity.Riesz.WindowLpNorm
import all SpontaneousStochasticity.Riesz.WindowPairing
import all SpontaneousStochasticity.Riesz.WindowLpPairing

/-! # Euclidean projection on localized realizations in Lemma 4.4 -/

public section

namespace SpontaneousStochasticity.Deductions.Riesz

open SpontaneousStochasticity.Riesz MeasureTheory Homogenization EuclideanProjection
open TranslationSpectral Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open scoped ComplexInnerProductSpace

/-- The translation orbit restricted to the cube of side R. -/
@[expose] noncomputable def orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Space d → H ≃ₗᵢ[ℂ] H) (hcont : ∀ f, Continuous fun x => U x f)
    {R : ℝ} (hR : R ≠ 0) (f : H) :=
  rieszWindowedOrbit U f (hcont f) _ (memLp_indicator_const 2
    (cubeMeas d R) (1 : ℂ) (Or.inr (cubeFin d hR)))

/-- The real product pairing per unit volume. -/
@[expose] noncomputable def pairing (hP : ShellLaw d gamma cstar P)
    {R : ℝ} (hR : R ≠ 0) (F G : Lp (HilbertVec d) 2 P.toMeasure) : ℝ :=
  let W := orbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP) hR
  (∑ i : Fin d, inner ℂ (W (rieszComplexCoordinate i G))
    (∑ j : Fin d, rieszSpatialGradientEntry i j (W (rieszComplexCoordinate j F)))).re /
      (volume (cube d R)).toReal

private theorem cubeSamples (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    {R : ℝ} (hR : R ≠ 0)
    (F G : Lp (HilbertVec d) 2 P.toMeasure)
    {f g : ShellSequence d → HilbertVec d} (hf : Measurable f) (hg : Measurable g)
    (hF : (⇑F) =ᵐ[P.toMeasure] f) (hG : (⇑G) =ᵐ[P.toMeasure] g)
    {A B : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) (hB : ∀ ω, ‖g ω‖ ≤ B) :
    let W := orbit (shellEuclideanTranslation hP)
      (continuous_shellEuclideanTranslation hP) hR
    let hs := cubeMeas d R
    let ht := cubeFin d hR
    (∑ i : Fin d, inner ℂ (W (rieszComplexCoordinate i G))
      (∑ j : Fin d, rieszSpatialGradientEntry i j (W (rieszComplexCoordinate j F)))).re =
      ∫ ω, inner ℝ (rieszWindowedSampleL2 hs ht hg hB ω)
        (euclideanGradientProjection d (rieszWindowedSampleL2 hs ht hf hA ω)) ∂P.toMeasure := by
  dsimp only
  let hs := cubeMeas d R
  let ht := cubeFin d hR
  simp only [inner_sum, orbit]
  simp_rw [windowPairing_entry hs ht hf hg hA hB hP F G hF hG,
    inner_spatialSamples_eq_real_sampleFourierPair hs ht hf hg hA hB hd]
  have hi (i j : Fin d) : Integrable (fun ω =>
      ∫ w, sampleFourierPair (cube d R) f g i j ω w) P.toMeasure :=
    (integrable_sampleFourierPair (P := P) hs ht hf hg hA hB i j).integral_prod_left
  simp_rw [← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact (integral_re (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)))).symm

/-- Hölder in space and then in the sample cancels the volume of the cube. -/
theorem abs_pairing_le
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    {R : ℝ} (hR : R ≠ 0)
    {p q : ℝ} (hpq : p.HolderConjugate q) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hEucl : ∀ F : SpatialVectorL2 d, MemLp (⇑F) (ENNReal.ofReal p) volume →
      MemLp (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ∧
        eLpNorm (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (⇑F) (ENNReal.ofReal p) volume)
    (F G : Lp (HilbertVec d) 2 P.toMeasure)
    {f g : ShellSequence d → HilbertVec d} (hf : Measurable f) (hg : Measurable g)
    (hF : (⇑F) =ᵐ[P.toMeasure] f) (hG : (⇑G) =ᵐ[P.toMeasure] g)
    {A B : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) (hB : ∀ ω, ‖g ω‖ ≤ B) :
    |pairing hP hR F G| ≤
      C.toReal * lpNorm f (ENNReal.ofReal p) P.toMeasure * lpNorm g (ENNReal.ofReal q) P.toMeasure := by
  let s := cube d R
  let hs := cubeMeas d R
  let ht := cubeFin d hR
  let V := (volume s).toReal
  have hV : 0 < V := ENNReal.toReal_pos (cubePos d hR).ne' ht
  let F₀ := rieszWindowedSampleL2 hs ht hf hA
  let G₀ := rieszWindowedSampleL2 hs ht hg hB
  let f₀ (ω : ShellSequence d) := lpNorm (rieszWindowedSample s f ω) (ENNReal.ofReal p) volume
  let g₀ (ω : ShellSequence d) := lpNorm (rieszWindowedSample s g ω) (ENNReal.ofReal q) volume
  have hnorm (ω : ShellSequence d) :
      ‖inner ℝ (G₀ ω) (euclideanGradientProjection d (F₀ ω))‖ ≤ C.toReal * (f₀ ω * g₀ ω) := by
    have hF' := ae_rieszWindowedSampleL2 hs ht hf hA ω
    have hG' := ae_rieszWindowedSampleL2 hs ht hg hB ω
    have hF₀ := (memLp_congr_ae hF').mpr (memLp_rieszWindowedSample hs ht hf hA ω (ENNReal.ofReal p))
    have hG₀ := (memLp_congr_ae hG').mpr (memLp_rieszWindowedSample hs ht hg hB ω (ENNReal.ofReal q))
    obtain ⟨hq, hqb⟩ := hEucl (F₀ ω) hF₀
    rw [real_inner_comm (euclideanGradientProjection d (F₀ ω)) (G₀ ω)]
    change |inner ℝ (euclideanGradientProjection d (F₀ ω)) (G₀ ω)| ≤ _
    have hGnorm : lpNorm (⇑(G₀ ω)) (ENNReal.ofReal q) volume = g₀ ω :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hG')
    have hFnorm : lpNorm (⇑(F₀ ω)) (ENNReal.ofReal p) volume = f₀ ω :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hF')
    refine (abs_inner_spatialLp_le _ _ hpq hq hG₀).trans ?_
    rw [hGnorm, ← mul_assoc, ← hFnorm]
    exact mul_le_mul_of_nonneg_right (real_eLpNorm_le_mul hqb hC hF₀) lpNorm_nonneg
  have hf₀ : MemLp f₀ (ENNReal.ofReal p) P.toMeasure := memLp_windowedSampleLpNorm hs ht hf hA hpq.pos
  have hg₀ : MemLp g₀ (ENNReal.ofReal q) P.toMeasure := memLp_windowedSampleLpNorm hs ht hg hB hpq.symm.pos
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ⟨by simpa only [inv_one] using hpq.inv_add_inv_ennreal⟩
  have hI : Integrable (fun ω => C.toReal * (f₀ ω * g₀ ω)) P.toMeasure :=
    (hf₀.integrable_mul hg₀).const_mul C.toReal
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ => show 0 ≤ f₀ _ from lpNorm_nonneg)
    (ae_of_all _ fun _ => show 0 ≤ g₀ _ from lpNorm_nonneg) hf₀ hg₀
  rw [integral_windowedSampleLpNorm_pow hP hs ht hf hA hpq.pos,
    integral_windowedSampleLpNorm_pow hP hs ht hg hB hpq.symm.pos] at hH
  have hFn : lpNorm f (ENNReal.ofReal p) P.toMeasure =
      (∫ ω, ‖f ω‖ ^ p ∂P.toMeasure) ^ (1 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.nonneg, one_div]
  have hGn : lpNorm g (ENNReal.ofReal q) P.toMeasure =
      (∫ ω, ‖g ω‖ ^ q ∂P.toMeasure) ^ (1 / q) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.symm.nonneg, one_div]
  have hH' : (∫ ω, f₀ ω * g₀ ω ∂P.toMeasure) ≤
      V * (lpNorm f (ENNReal.ofReal p) P.toMeasure * lpNorm g (ENNReal.ofReal q) P.toMeasure) := by
    change _ ≤ (V * (∫ ω, ‖f ω‖ ^ p ∂P.toMeasure)) ^ (1 / p) *
      (V * (∫ ω, ‖g ω‖ ^ q ∂P.toMeasure)) ^ (1 / q) at hH
    rw [Real.mul_rpow hV.le (integral_nonneg fun _ => by positivity),
      Real.mul_rpow hV.le (integral_nonneg fun _ => by positivity), ← hFn, ← hGn,
      mul_mul_mul_comm, ← Real.rpow_add hV, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one] at hH
    exact hH
  rw [pairing, cubeSamples hd hP hR F G hf hg hF hG hA hB,
    abs_div, abs_of_nonneg hV.le, div_le_iff₀ hV]
  change |∫ ω, inner ℝ (G₀ ω) (euclideanGradientProjection d (F₀ ω)) ∂P.toMeasure| ≤ _
  calc
    _ ≤ ∫ ω, ‖inner ℝ (G₀ ω) (euclideanGradientProjection d (F₀ ω))‖ ∂P.toMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C.toReal * (f₀ ω * g₀ ω) ∂P.toMeasure :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI (ae_of_all _ hnorm)
    _ ≤ C.toReal * (V * (lpNorm f (ENNReal.ofReal p) P.toMeasure *
        lpNorm g (ENNReal.ofReal q) P.toMeasure)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hH' ENNReal.toReal_nonneg
    _ = _ := by ring

end SpontaneousStochasticity.Deductions.Riesz
