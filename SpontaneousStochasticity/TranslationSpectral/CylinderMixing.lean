module

public import SpontaneousStochasticity.TranslationSpectral.Action
public import SpontaneousStochasticity.TranslationSpectral.Cylinders
import SpontaneousStochasticity.Shell.WindowIndependence
import Mathlib.MeasureTheory.Measure.Real

/-! # Decorrelation of finite shell cylinders

Far along the ray through the all-ones vector, any two finite evaluations
are separated by more than the dependence range of their coarsest shell.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
  MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem measurable_finiteEval_shifted_lower (s : Finset (ℤ × Vec d))
    {r : ℤ} (hr : ∀ p : s, p.1.1 ≤ r) (v : Vec d) :
    @Measurable _ _ (Shell.lowerSigma r (range fun p : s => p.1.2 + v)) _
      (shellFiniteEval s ∘ ShellField.translateSequence v) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma r (range fun p : s => p.1.2 + v)
  apply Measurable.of_eval
  intro p
  change Measurable (fun j : ShellSequence d => j p.1.1 (p.1.2 + v))
  apply Measurable.of_comap_le
  change _ ≤ Shell.lowerSigma r (range fun p : s => p.1.2 + v)
  rw [Shell.lowerSigma, Shell.restrictionSigma_eq_iSup]
  exact le_iSup_of_le p.1.1 (le_iSup_of_le (hr p)
    (le_iSup_of_le (p.1.2 + v) (le_iSup_of_le (mem_range_self p) le_rfl)))

private theorem eventually_finiteEval_windows_separated (hd : 0 < d)
    (s t : Finset (ℤ × Vec d)) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ⦃x y : Vec d⦄, x ∈ range (fun p : s => p.1.2 + 0) →
      y ∈ range (fun p : t => p.1.2 + n • (fun _ => 1 : Vec d)) → a ≤ vecNorm (x - y) := by
  let i : Fin d := ⟨0, hd⟩
  have hb : ∀ᶠ n : ℕ in atTop, ∀ (p : s) (q : t), a + p.1.2 i - q.1.2 i ≤ (n : ℝ) :=
    eventually_all.2 fun p => eventually_all.2 fun q =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (a + p.1.2 i - q.1.2 i)
  filter_upwards [hb] with n hn x y hx hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  let w : Vec d := (p.1.2 + 0) - (q.1.2 + n • (fun _ => 1))
  have hw : w i = p.1.2 i - (q.1.2 i + (n : ℝ)) := by
    simp [w, nsmul_eq_mul]
  have hi : |w i| ≤ vecNorm w := by
    have h := PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 w) i
    simpa only [Real.norm_eq_abs, vecNorm] using h
  exact (show a ≤ -(w i) by rw [hw]; linarith [hn p q]).trans ((neg_le_abs _).trans hi)

private theorem eventually_finiteEval_cylinder_measure_inter (hP : ShellLaw d gamma cstar P)
    (s t : Finset (ℤ × Vec d)) {B : Set (s → Mat d)} {D : Set (t → Mat d)}
    (hB : MeasurableSet B) (hD : MeasurableSet D) :
    ∀ᶠ n : ℕ in atTop,
      P.toMeasure (shellFiniteEval s ⁻¹' B ∩
        (shellFiniteEval t ∘ ShellField.translateSequence (n • (fun _ => 1 : Vec d))) ⁻¹' D) =
      P.toMeasure (shellFiniteEval s ⁻¹' B) * P.toMeasure (shellFiniteEval t ⁻¹' D) := by
  have hd : 0 < d := by
    obtain ⟨hp, _, _, _, _⟩ := hP
    exact (by decide : 0 < 2).trans_le hp.dimension
  obtain ⟨r, hr⟩ := (s ∪ t).finite_toSet.image Prod.fst |>.bddAbove
  have hrs (p : s) : p.1.1 ≤ r :=
    hr (mem_image_of_mem _ (Finset.mem_union_left _ p.property))
  have hrt (q : t) : q.1.1 ≤ r :=
    hr (mem_image_of_mem _ (Finset.mem_union_right _ q.property))
  filter_upwards [eventually_finiteEval_windows_separated hd s t
    (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r)] with n hn
  let v : Vec d := n • (fun _ => 1)
  have hi := Shell.indep_lowerSigma_of_separated hP r hn
  have h₁ := (measurable_finiteEval_shifted_lower s hrs 0) hB
  have h₂ := (measurable_finiteEval_shifted_lower t hrt v) hD
  have hEq : shellFiniteEval s ∘ ShellField.translateSequence (0 : Vec d) = shellFiniteEval s := by
    funext j p
    change ShellField.translate (0 : Vec d) (j p.1.1) p.1.2 = _
    rw [ShellField.translate_zero]
    rfl
  rw [hEq] at h₁
  rw [(Indep_iff _ _ _).1 hi _ _ h₁ h₂]
  rw [preimage_comp, (Shell.measurePreserving_translate hP v).measure_preimage
    ((measurable_shellFiniteEval t hD).nullMeasurableSet)]

/-- Correlations of cylinder indicators factor exactly for sufficiently large
integer translations along the all-ones vector. -/
theorem eventually_shellTranslation_cylinder_inner (hP : ShellLaw d gamma cstar P)
    (s t : Finset (ℤ × Vec d)) {B : Set (s → Mat d)} {D : Set (t → Mat d)}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (b c : ℂ) :
    ∀ᶠ n : ℕ in atTop,
      ⟪indicatorConstLp 2 (measurable_shellFiniteEval s hB) (measure_ne_top P.toMeasure _) b,
        shellTranslation hP (n • (fun _ => 1 : Vec d))
          (indicatorConstLp 2 (measurable_shellFiniteEval t hD) (measure_ne_top P.toMeasure _) c)⟫ =
        (conj b * c) * (P.toMeasure.real (shellFiniteEval s ⁻¹' B) *
          P.toMeasure.real (shellFiniteEval t ⁻¹' D)) := by
  let S := shellFiniteEval s ⁻¹' B
  let T := shellFiniteEval t ⁻¹' D
  let f := indicatorConstLp 2 (measurable_shellFiniteEval s hB) (measure_ne_top P.toMeasure _) b
  let g := indicatorConstLp 2 (measurable_shellFiniteEval t hD) (measure_ne_top P.toMeasure _) c
  have hf : (f : ShellSequence d → ℂ) =ᵐ[P.toMeasure] S.indicator (fun _ => b) :=
    indicatorConstLp_coeFn
  have hg : (g : ShellSequence d → ℂ) =ᵐ[P.toMeasure] T.indicator (fun _ => c) :=
    indicatorConstLp_coeFn
  filter_upwards [eventually_finiteEval_cylinder_measure_inter hP s t hB hD] with n hn
  let v : Vec d := n • (fun _ => 1)
  let W := (shellFiniteEval t ∘ ShellField.translateSequence v) ⁻¹' D
  have hW : MeasurableSet W := ((measurable_shellFiniteEval t).comp
    (Shell.measurePreserving_translate hP v).measurable) hD
  have hst : MeasurableSet (S ∩ W) := (measurable_shellFiniteEval s hB).inter hW
  change ⟪f, shellTranslation hP v g⟫ =
    (conj b * c) * ((P.toMeasure.real S : ℂ) * (P.toMeasure.real T : ℂ))
  have hmass : P.toMeasure (S ∩ W) = P.toMeasure S * P.toMeasure T := hn
  rw [← Complex.ofReal_mul, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← hmass,
    L2.inner_def, mul_comm, ← Complex.real_smul]
  change _ = P.toMeasure.real (S ∩ W) • (conj b * c)
  rw [← setIntegral_const, ← integral_indicator hst]
  apply integral_congr_ae
  filter_upwards [hf, (ae_shellTranslation hP v g).trans
    ((Shell.measurePreserving_translate hP v).quasiMeasurePreserving.ae_eq_comp hg)] with j h₁ h₂
  rw [RCLike.inner_apply', h₁, h₂]
  change conj (S.indicator (fun _ => b) j) * T.indicator (fun _ => c)
    (ShellField.translateSequence v j) = (S ∩ W).indicator (fun _ => conj b * c) j
  have hw : j ∈ W ↔ ShellField.translateSequence v j ∈ T := Iff.rfl
  by_cases hS : j ∈ S <;> by_cases hT : ShellField.translateSequence v j ∈ T <;>
    simp [Set.mem_inter_iff, hw, hS, hT]

end SpontaneousStochasticity.TranslationSpectral
