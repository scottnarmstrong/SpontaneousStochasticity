module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! # Orthogonality of the stationary matrix multiplier

The scalar Borel calculus takes real symbols to symmetric operators and
preserves finite sums and products. Thus the real symmetric idempotent
matrix symbol induces an orthogonal projection in complex L² coordinates.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral
open scoped ENNReal BigOperators ComplexInnerProductSpace ComplexConjugate

section Calculus

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
  (hcont : ∀ f, Continuous fun x => U x f)

private theorem inner_boundedMultiplier (a : E → ℂ) (ha : Measurable a)
    {M : ℝ} (hb : ∀ ξ, ‖a ξ‖ ≤ M) (f : H) :
    ⟪f, unitaryBoundedMultiplier U hzero hadd hcont a ha hb f⟫ =
      ∫ ξ, a ξ ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) := by
  rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f
    (MemLp.of_bound ha.aestronglyMeasurable M (ae_of_all _ hb)), inner_unitarySpectralApply]

private theorem boundedMultiplier_eq_sum {ι : Type*} (s : Finset ι)
    (a : E → ℂ) (ha : Measurable a) {M : ℝ} (hb : ∀ ξ, ‖a ξ‖ ≤ M)
    (b : ι → E → ℂ) (hbmeas : ∀ i, Measurable (b i)) (B : ι → ℝ)
    (hbB : ∀ i ξ, ‖b i ξ‖ ≤ B i) (hs : ∀ ξ, a ξ = ∑ i ∈ s, b i ξ) :
    unitaryBoundedMultiplier U hzero hadd hcont a ha hb =
      ∑ i ∈ s, unitaryBoundedMultiplier U hzero hadd hcont (b i) (hbmeas i) (hbB i) := by
  apply ContinuousLinearMap.coe_inj.mp
  apply (ext_inner_map _ _).mp
  intro f
  change ⟪unitaryBoundedMultiplier U hzero hadd hcont a ha hb f, f⟫ =
    ⟪(∑ i ∈ s, unitaryBoundedMultiplier U hzero hadd hcont (b i) (hbmeas i) (hbB i)) f, f⟫
  suffices he : ⟪f, unitaryBoundedMultiplier U hzero hadd hcont a ha hb f⟫ =
      ⟪f, (∑ i ∈ s, unitaryBoundedMultiplier U hzero hadd hcont (b i) (hbmeas i) (hbB i)) f⟫ by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he
  rw [inner_boundedMultiplier, _root_.sum_apply, inner_sum]
  simp_rw [inner_boundedMultiplier, hs]
  apply integral_finsetSum
  intro i _
  exact Integrable.of_bound (hbmeas i).aestronglyMeasurable (B i) (ae_of_all _ (hbB i))

private theorem boundedMultiplier_symmetric (a : E → ℝ) (ha : Measurable (fun ξ => (a ξ : ℂ)))
    {M : ℝ} (hb : ∀ ξ, ‖(a ξ : ℂ)‖ ≤ M) :
    (unitaryBoundedMultiplier U hzero hadd hcont _ ha hb : H →ₗ[ℂ] H).IsSymmetric := by
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro f
  rw [← inner_conj_symm, Complex.conj_conj]
  change ⟪f, unitaryBoundedMultiplier U hzero hadd hcont _ ha hb f⟫ =
    (starRingEnd ℂ) ⟪f, unitaryBoundedMultiplier U hzero hadd hcont _ ha hb f⟫
  rw [inner_boundedMultiplier, integral_complex_ofReal, Complex.conj_ofReal]

end Calculus

section Shell

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradientSymbol_entry_mul_sum (ξ : EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    euclideanGradientSymbol ξ i k =
      ∑ j : Fin d, euclideanGradientSymbol ξ i j * euclideanGradientSymbol ξ j k := by
  by_cases h : ξ = 0
  · simp [h, euclideanGradientSymbol_zero]
  · have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
    let A : ℝ := ‖ξ‖ ^ 2
    change ξ i * ξ k / A = ∑ j, (ξ i * ξ j / A) * (ξ j * ξ k / A)
    have hprod (j : Fin d) : (ξ i * ξ j / A) * (ξ j * ξ k / A) =
        (ξ i * ξ k / A ^ 2) * (ξ j ^ 2) := by ring
    simp_rw [hprod]
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    change _ = (ξ i * ξ k / A ^ 2) * A
    field_simp [show A ≠ 0 from hn]

private noncomputable def entryMultiplier (hP : ShellLaw d gamma cstar P) (i j : Fin d) :
    Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure :=
  unitaryBoundedMultiplier (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    (fun ξ => (euclideanGradientSymbol ξ i j : ℂ)) (measurable_complexGradientSymbol_entry i j)
    (norm_complexGradientSymbol_entry_le i j)

private theorem shellGradientMultiplier_apply (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) (i : Fin d) :
    shellGradientMultiplier hP f i = ∑ j, entryMultiplier hP i j (f j) := by
  simp only [shellGradientMultiplier, entryMultiplier, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply]

private theorem sum_comp_entryMultiplier (hP : ShellLaw d gamma cstar P) (i k : Fin d) :
    entryMultiplier hP i k = ∑ j, (entryMultiplier hP i j).comp (entryMultiplier hP j k) := by
  unfold entryMultiplier
  let a (i j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := euclideanGradientSymbol ξ i j
  have ha := measurable_complexGradientSymbol_entry (d := d)
  have hn := norm_complexGradientSymbol_entry_le (d := d)
  have h := boundedMultiplier_eq_sum (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) Finset.univ (a i k) (ha i k) (hn i k)
    (fun j ξ => a i j ξ * a j k ξ) (fun j => (ha i j).mul (ha j k)) (fun _ => 1 * 1)
    (fun j ξ => (norm_mul _ _).le.trans
      (mul_le_mul (hn i j ξ) (hn j k ξ) (norm_nonneg _) zero_le_one))
    (fun ξ => by
      dsimp only [a]
      exact_mod_cast gradientSymbol_entry_mul_sum ξ i k)
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  exact unitaryBoundedMultiplier_mul (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) (a i j) (ha i j) (hn i j)
    (a j k) (ha j k) (hn j k)

/-- The stationary Riesz matrix multiplier is idempotent. -/
theorem shellGradientMultiplier_idempotent (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) :
    shellGradientMultiplier hP (shellGradientMultiplier hP f) = shellGradientMultiplier hP f := by
  funext i
  simp only [shellGradientMultiplier_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [sum_comp_entryMultiplier, _root_.sum_apply]
  rfl

/-- Symmetry of the matrix multiplier for the sum of the scalar L² inner products. -/
theorem shellGradientMultiplier_inner_comm (hP : ShellLaw d gamma cstar P)
    (f g : Fin d → Lp ℂ 2 P.toMeasure) :
    ∑ i, ⟪shellGradientMultiplier hP f i, g i⟫ =
      ∑ i, ⟪f i, shellGradientMultiplier hP g i⟫ := by
  simp only [shellGradientMultiplier_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hs : (entryMultiplier hP j i).toLinearMap.IsSymmetric := by
    exact boundedMultiplier_symmetric (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) (fun ξ => euclideanGradientSymbol ξ j i)
      (measurable_complexGradientSymbol_entry j i) (norm_complexGradientSymbol_entry_le j i)
  have hswap : entryMultiplier hP j i = entryMultiplier hP i j := by
    unfold entryMultiplier
    have he : (fun ξ : EuclideanSpace ℝ (Fin d) => (euclideanGradientSymbol ξ j i : ℂ)) =
        fun ξ => (euclideanGradientSymbol ξ i j : ℂ) := by
      funext ξ
      simp only [euclideanGradientSymbol, mul_comm (ξ j) (ξ i)]
    congr
  exact (hs (f i) (g j)).trans (congrArg (fun T => ⟪f i, T (g j)⟫) hswap)

end Shell

end SpontaneousStochasticity.Riesz
